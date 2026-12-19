#!/usr/bin/env python3
"""vgunzip_test.py WORK: the test of PREDICTIONS-S4-GUNZIP.md. Every good file must come out equal to `gzip -dc`'s output, and every bad one must be
refused, and by which part is counted. Then the controls GY1 to GY7. Exit 0 iff the results are the recorded ones (WANT). How the 64 flipped bits
divide, and what the system's gzip says, depend on its version and on zlib's, so they are printed and not compared."""
import collections, os, random, struct, subprocess, sys, zlib
from concurrent.futures import ThreadPoolExecutor
import vgunzip as vg

here = os.path.dirname(os.path.abspath(__file__))
work = os.path.abspath(sys.argv[1])
os.makedirs(work, exist_ok=True)
WIDE = min(6, os.cpu_count() or 2)
PIN = 'c062b1f3'
WANT = (413, 413, {'magic number': 'header', 'method': 'header', 'reserved flag': 'header', 'cut in the header': 'header', 'cut in the body': 'length',
                   'cut in the trailer': 'length', 'a CRC bit': 'CRC', 'a length bit': 'program', 'a second member': 'program',
                   'the same member twice': 'trailing', 'a zero byte after': 'program'}, 64, True, 0,
        {'TIMEOUT': 'check', 'DIED9': 'check', 'EXIT3': 'check'}, (75, 2), (1, []),
        (2, {'buffered': 1, 'unbuffered': 1}), 1)


def gz(args, data):
    return subprocess.run(['gzip', *args], input=data, capture_output=True)


def member(data, level=6, head=b'\x1f\x8b\x08\x00\0\0\0\0\0\xff'):
    c = zlib.compressobj(level, zlib.DEFLATED, -15)
    return head + c.compress(data) + c.flush() + struct.pack('<II', zlib.crc32(data), len(data) & 0xffffffff)


def good():
    names = subprocess.run(['git', 'ls-tree', '-r', '--name-only', PIN, '.'], cwd=here, capture_output=True, text=True, check=True).stdout.split()
    files = {n: subprocess.run(['git', 'show', f'{PIN}:./{n}'], cwd=here, capture_output=True, check=True).stdout for n in names}
    out = {f'{n} -{l}': gz([f'-{l}', '-c'], d).stdout for n, d in files.items() for l in (1, 6, 9)}
    text = b''.join(files[n] for n in sorted(files))
    made = {'empty': b'', 'one byte': b'a', 'zeros': bytes(10 ** 6), 'random': random.Random(1).randbytes(10 ** 6), 'text 1 MB': (text * 2)[:10 ** 6],
            'text 20 MB': (text * 30)[:2 * 10 ** 7]}
    out |= {f'{n} zlib {l}': member(d, l) for n, d in made.items() for l in (0, 1, 6, 9)}
    out['a name'] = member(made['text 1 MB'], 9, b'\x1f\x8b\x08\x08\0\0\0\0\0\x03a name\0')
    h = b'\x1f\x8b\x08\x1e\0\0\0\0\0\x03' + struct.pack('<H', 5) + b'extra' + b'name\0' + b'a comment\0'
    out['all fields'] = member(made['text 1 MB'], 9, h + struct.pack('<H', zlib.crc32(h) & 0xffff))
    return out, member(files['run.c'], 9)


def flip(d, bit):
    b = bytearray(d)
    b[bit // 8] ^= 1 << bit % 8
    return bytes(b)


def bad(d):
    """{name: file} from one good file d with a header of 10 bytes"""
    n, r = len(d), random.Random(2)
    out = {'magic number': flip(d, 0), 'method': flip(d, 16), 'reserved flag': flip(d, 8 * 3 + 5), 'cut in the header': d[:7], 'cut in the body': d[:n // 2],
           'cut in the trailer': d[:-3], 'a CRC bit': flip(d, 8 * (n - 8) + 5), 'a length bit': flip(d, 8 * (n - 4) + 3), 'a second member': d + member(b'more'),
           'the same member twice': d + d, 'a zero byte after': d + b'\0'}
    return out | {f'body bit {b}': flip(d, b) for b in sorted(r.sample(range(80, 8 * (n - 8)), 64))}


def ask(d, image=None):
    try:
        return 'ok', vg.gunzip(d, work, image)
    except vg.Refused as e:
        return e.args[0], None


def both(files):
    """{name: (our verdict, our output, gzip's exit, gzip's output)}"""
    with ThreadPoolExecutor(WIDE) as e:
        rows = e.map(lambda n: (n, *ask(files[n]), *(lambda r: (r.returncode, r.stdout))(gz(['-dc'], files[n]))), files)
        return {n: r for n, *r in rows}


def second_run(d, verdict):
    """the answer on d + d when the run that looks for data after the stream ends in `verdict`"""
    real = vg.inflate
    vg.inflate = lambda *a: [real(*a)[0], (verdict, b'')]
    try:
        return ask(d + d)[0]
    finally:
        vg.inflate = real


def command(k, d, want):
    """the program as a user runs it, in a folder of its own: exit 0 and gzip's bytes, or (want is None) exit 1, a reason, and nothing written"""
    t = f'{work}/cli{k}'
    os.makedirs(t)
    with open(f'{t}/f.gz', 'wb') as f:
        f.write(d)
    r = subprocess.run([sys.executable, '-B', f'{here}/vgunzip.py', f'{t}/f.gz'], capture_output=True, text=True)
    left = sorted(os.listdir(t))
    if want is None:
        return r.returncode == 1 and left == ['f.gz'] and r.stdout == '' and r.stderr.startswith('vgunzip: ') and 'refused by the ' in r.stderr
    return r.returncode == 0 and left == ['f', 'f.gz'] and open(f'{t}/f', 'rb').read() == want


def to_stdout(d):
    """what `vgunzip.py -c` writes, if it exits 0"""
    with open(f'{work}/c.gz', 'wb') as f:
        f.write(d)
    r = subprocess.run([sys.executable, '-B', f'{here}/vgunzip.py', '-c', f'{work}/c.gz'], capture_output=True)
    return r.stdout if r.returncode == 0 else None


# the program with a disk that fills up. `output`: after the decompression, no file may be longer than 4,096 bytes. `second`: the input of the run that
# looks for data after the stream cannot be written; as soon as that has failed, there is room again
FULL = """import resource, sys
sys.path.insert(0, sys.argv[1])
import vgunzip
hard = resource.getrlimit(resource.RLIMIT_FSIZE)[1]
room = lambda n: resource.setrlimit(resource.RLIMIT_FSIZE, (n, hard))
real = vgunzip.gunzip
def output(*a):
    out = real(*a)
    room(4096)
    return out
def second(path, *a):
    f = open(path, *a)
    if path.endswith('/1.in'):
        room(0)
    return f
if sys.argv[2] == 'output':
    vgunzip.gunzip = output
else:
    vgunzip.open = second
    sys.unraisablehook = lambda _: room(hard)
sys.argv = ['vgunzip.py'] + sys.argv[3:]
sys.exit(vgunzip.main())
"""


def full(name, which, d, *args, **env):
    """(exit status, the files left beside f.gz) of the program on d, with that disk; with -c the output goes to a file too"""
    t = f'{work}/full-{name}'
    os.makedirs(t)
    with open(f'{t}/f.gz', 'wb') as f:
        f.write(d)
    with open(f'{work}/full-{name}.out', 'wb') as o:
        rc = subprocess.run([sys.executable, '-B', '-c', FULL, here, which, *args, f'{t}/f.gz'], stdout=o, stderr=subprocess.PIPE,
                            env={k: v for k, v in os.environ.items() if k != 'PYTHONUNBUFFERED'} | env).returncode
    return rc, sorted(set(os.listdir(t)) - {'f.gz'})


def main():
    vg.build(work)
    files, one = good()
    G = both(files)
    same = sum(v == 'ok' and out == o and rc == 0 for v, out, rc, o in G.values())
    print(f'GZ1 good files {len(G)}, equal to gzip -dc {same}; bytes out {sum(len(o) for _, _, _, o in G.values())}')
    for n, (v, out, rc, o) in G.items():
        if not (v == 'ok' and out == o and rc == 0):
            print('   DIFFERS', n, v, rc)
    B = both(bad(one))
    named = {n: r for n, r in B.items() if not n.startswith('body bit')}
    for n, (v, _, rc, _) in named.items():
        print(f'GZ2 {n}: refused by the {v}; gzip exit {rc}' if v != 'ok' else f'GZ2 {n}: ACCEPTED; gzip exit {rc}')
    by = collections.Counter(v for n, (v, *_) in B.items() if n not in named)
    gzbad = sum(rc == 0 for n, (_, _, rc, _) in B.items() if n not in named)
    print(f'GZ3 64 body bits: {dict(sorted(by.items()))}; accepted by gzip {gzbad}')
    img = bytearray(open(vg.IMAGE, 'rb').read())
    img[img.index(b'\x0f\x8d') + 1] = 0x8c
    open(f'{work}/mutant.bin', 'wb').write(img)
    real = vg.SHA
    vg.SHA = {f'{work}/mutant.bin': real[vg.IMAGE]}
    try:
        vg.build(work)
        gy1 = False
    except vg.Refused as e:
        gy1 = e.args[0] == 'image'
    vg.SHA = real
    gy2 = collections.Counter(ask(files[n], f'{work}/mutant.bin')[0] for n in ('run.c -9', 'empty zlib 6', 'a name'))
    print(f'GY1 the changed image is refused: {gy1}; GY2 run unchecked, on 3 files: {dict(gy2)}')
    gy3 = {v: second_run(one, v) for v in ('TIMEOUT', 'DIED9', 'EXIT3')}
    print(f'GY3 a second member, when the run that looks for it ends badly: {gy3}')
    with ThreadPoolExecutor(WIDE) as e:
        no = sum(e.map(lambda x: command(x[0], x[1], None), enumerate(bad(one).values())))
        yes = sum(e.map(lambda n: command(n.replace(' ', '_'), files[n], G[n][3]), ('a name', 'text 1 MB zlib 6')))
    print(f'GY4 as a command: {no} of {len(B)} bad files exit 1, say why and leave nothing; {yes} of 2 good files are written')
    long = member(bytes(65000))
    gy5 = full('file', 'output', long)
    print(f'GY5 an output file that fails after 4,096 bytes: exit {gy5[0]}, left {gy5[1]}')
    gy6 = (sum(to_stdout(files[n]) == G[n][3] for n in ('a name', 'text 1 MB zlib 6')),
           {'buffered': full('c', 'output', long, '-c')[0], 'unbuffered': full('u', 'output', long, '-c', PYTHONUNBUFFERED='1')[0]})
    print(f'GY6 with -c: {gy6[0]} of 2 good files; exit status when standard output fails after 4,096 bytes: {gy6[1]}')
    half = member(random.Random(3).randbytes(3000))
    gy7 = full('second', 'second', half * 2)[0]
    print(f"GY7 two members, and the second run's input cannot be written: exit {gy7}")
    got = (len(G), same, {n: v for n, (v, *_) in named.items()}, sum(by.values()) - by['ok'], gy1, gy2['ok'], gy3, (no, yes), gy5, gy6, gy7)
    print('VGUNZIP-END', 'as recorded' if got == WANT else f'recorded: {WANT}; now: {got}')
    return 0 if got == WANT else 1


if __name__ == '__main__':
    sys.exit(main())
