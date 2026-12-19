#!/usr/bin/env python3
"""vgunzip.py [-c | -o OUT] [--image P.bin] FILE.gz: decompress one gzip file. The DEFLATE part runs on s4/image/deflate.P.bin, the machine code that
the proved compiler emits for the proved DEFLATE program (s4/RESULTS-S4-DEFLATE-ROOM.md says what is proved, and of what).
NOT PROVED: everything else. This script, the C file that maps the memory (run.c), the gzip header, the CRC-32 and the length checks are ordinary code;
that the processor runs the bytes as the x86 model says is tested only. So this is not a proved gunzip.
Refused, with exit 1 and no output: a bad header, a stream that the program rejects, data after the stream (a second member too), a wrong length or
CRC-32. A write that fails is exit 1 too: an output file is then not there at all, but with -c the first bytes may be out already. The header's optional
CRC-16 is skipped, not checked. Memory: 8 bytes for each byte of input and of output."""
import argparse, hashlib, os, struct, subprocess, sys, tempfile, zlib

here = os.path.dirname(os.path.abspath(__file__))
IMAGE, LOOP = f'{here}/image/deflate.P.bin', f'{here}/image/deflate.H.bin'
SHA = {IMAGE: '7e98eb61b190ded6623d198b0f1e8d2180cde4c2fc789a9b1e1706cc761ae4ea',
       LOOP: 'eacf724a53f675a7b57b925bb6d906719d7269ee3af7c689b8c60bba627c4285'}


class Refused(Exception):
    """(the part that refused, why)"""


def header(d):
    """where the DEFLATE stream starts (RFC 1952, one member)"""
    if len(d) < 18:
        raise Refused('header', f'{len(d)} bytes is too short for a gzip file')
    if d[:2] != b'\x1f\x8b':
        raise Refused('header', 'not a gzip file')
    if d[2] != 8:
        raise Refused('header', f'compression method {d[2]}, not DEFLATE')
    flags, i = d[3], 10
    if flags & 0xe0:
        raise Refused('header', f'reserved flags {flags & 0xe0:#x}')
    if flags & 4:                                                 # an extra field
        i += 2 + int.from_bytes(d[i:i + 2], 'little')
    for bit in (8, 16):                                           # a file name, a comment: each ends with a zero byte
        if flags & bit:
            z = d.find(b'\0', i)
            if z < 0:
                raise Refused('header', 'a name or a comment has no end')
            i = z + 1
    i += 2 if flags & 2 else 0                                    # the CRC-16
    if i + 8 >= len(d):
        raise Refused('header', 'the file ends in the header')
    return i


def build(folder, image=None):
    """compile run.c, after the two images are found to be the recorded ones"""
    for path, want in SHA.items():
        if not (image and path == IMAGE) and hashlib.sha256(open(path, 'rb').read()).hexdigest() != want:
            raise Refused('image', f'{os.path.basename(path)} is not the recorded machine code')
    arch = ['-arch', 'x86_64'] if sys.platform == 'darwin' else []
    subprocess.run(['cc', *arch, '-O1', f'{here}/run.c', '-o', f'{folder}/run'], check=True)


def inflate(folder, streams, most, image=None):
    """run the machine code on each stream, at most `most` bytes of output: [(verdict, output)]"""
    with tempfile.TemporaryDirectory(dir=folder) as t:
        with open(f'{t}/jobs', 'w') as j:
            for k, s in enumerate(streams):
                with open(f'{t}/{k}.in', 'wb') as f:              # closed here: a write that fails must be an error, not a shorter stream
                    f.write(s)
                j.write(f'{k}\t{t}/{k}.in\t0\t{most}\n')
        limit = 30 + (sum(map(len, streams)) + most) / 1e5        # seconds; a megabyte takes less than one
        r = subprocess.run([f'{folder}/run', image or IMAGE, LOOP, 'x', t, f'{t}/jobs'], capture_output=True, text=True, env=os.environ | {'S4_TIMEOUT': str(limit)})
        rows = [l.split('\t') for l in r.stdout.splitlines()]
        if len(rows) != len(streams) or any(len(x) != 7 for x in rows):
            raise Refused('runner', f'run.c failed: {r.stderr.strip()[:200]}')
        return [(x[2], open(f'{t}/{x[0]}.0.bin', 'rb').read() if x[2] == 'DONE' else b'') for x in rows]


def gunzip(d, folder, image=None):
    i = header(d)
    body, (crc, size) = d[i:-8], struct.unpack('<II', d[-8:])
    if size > 1032 * len(body) + 258:                             # DEFLATE's greatest ratio
        raise Refused('length', f'{len(body)} bytes cannot hold {size}')
    (v, out), (w, _) = inflate(folder, [body, body[:-1]], size, image)
    if v != 'DONE':
        raise Refused('program', f'the stream is refused: {v}')
    if w == 'DONE':                                               # a stream that needs its last byte has none after it
        raise Refused('trailing', 'there is data after the end of the stream; a second member is not supported')
    if w != 'REJECT':                                             # a run that was stopped says nothing: the file may hold more
        raise Refused('check', f'the run that looks for data after the stream did not finish: {w}')
    if len(out) != size:
        raise Refused('length', f'{len(out)} bytes, and the file says {size}')
    if zlib.crc32(out) != crc:
        raise Refused('CRC', 'the CRC-32 is wrong')
    return out


def save(out, data):
    """all of it or nothing: written beside its place, then linked there. A file that exists is never replaced"""
    part = f'{out}.{os.getpid()}.part'
    f = open(part, 'xb')
    try:
        with f:
            f.write(data)
        os.link(part, out)
    finally:
        os.unlink(part)


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument('file'), a.add_argument('-c', action='store_true', help='write to standard output'), a.add_argument('-o', metavar='OUT')
    a.add_argument('--image', help='run this machine code instead, unchecked: for the controls only')
    a = a.parse_args()
    out = a.o or (a.file[:-3] if a.file.endswith('.gz') else None)
    try:
        if not a.c and (not out or os.path.exists(out)):
            raise Refused('output', f'{out} exists' if out else 'no name for the output: use -o or -c')
        with tempfile.TemporaryDirectory() as t:
            build(t, a.image)
            data = gunzip(open(a.file, 'rb').read(), t, a.image)
        try:
            if a.c:
                with open(1, 'wb') as f:                          # not sys.stdout: unbuffered, it can write a part and say nothing
                    f.write(data)
            else:
                save(out, data)
        except OSError as e:
            raise Refused('output', e.strerror)
    except (Refused, OSError) as e:
        part, why = e.args if isinstance(e, Refused) else ('system', ': '.join(str(x) for x in (e.strerror, e.filename) if x))
        print(f'vgunzip: {a.file}: refused by the {part}: {why}', file=sys.stderr)
        return 1
    what = 'UNCHECKED machine code' if a.image else f'the proved program (machine code {SHA[IMAGE][:12]})'
    print(f'vgunzip: {len(data)} bytes, decompressed by {what}. Not proved: the header, the length and CRC-32 checks, this script, run.c, the processor.', file=sys.stderr)
    return 0


if __name__ == '__main__':
    sys.exit(main())
