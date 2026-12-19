#!/usr/bin/env python3
"""crc_fn.py printer EMITCRC OUT   EmitCrc.lean's text for the program of `crc32_x86_fn` (S2B/FnCv.lean), whose code does not depend on crc or len
crc_fn.py run WORK              the 693 runs of crc_test.py on ONE image, nothing patched in it: PA6, PA7 and PB4 of PREDICTIONS-PARAMS.md
The runner is run_crc.c's text with four changes, made here: the image is not touched, env0 is two words lower, and crc and len are words behind the two capabilities.
Exit 0 iff every run gives zlib's value, the control gives the value of the length that it was told, and the image did not change."""
import os, subprocess, sys, zlib

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
sys.dont_write_bytecode = True
import crc_test as C


def edit(t, pairs):
    for a, b in pairs:
        assert t.count(a) == 1, (t.count(a), a[:70])
        t = t.replace(a, b)
    return t


def printer(src, out):
    t = edit(open(src, encoding='utf-8').read(), (
        ('import Brownfield.S2B.X86Cv\n', 'import Brownfield.S2B.FnCv\n'),
        ('def low (crc len : Int) := lower2T Γc (eTy crc len) []\n', 'def low (_ _ : Int) := (Brownfield.S2BX.cvFnP, Brownfield.S2BX.cvFnT)\n')))
    open(out, 'w', encoding='utf-8').write(t)


def runner(out):
    t = open(f'{here}/run_crc.c', encoding='utf-8').read()
    i, j = t.index('  uint64_t off[2], was[2];\n'), t.index('  uint64_t tab[256];\n')
    t = t[:i] + t[j:]
    t = edit(t, (('#define ENV0  (ENVLO + ROOM - 32)', '#define ENV0  (ENVLO + ROOM - 48)'),
                 ('    for (int i = 0; i < 2; i++) memcpy((char *)BASE + off[i], &arg[i], 8);\n', ''),
                 ('W(ENV0 + 24) = len ? len : 1;', 'W(ENV0 + 24) = len ? len : 1; W(ENV0 + 32) = arg[0]; W(ENV0 + 40) = arg[1];')))
    assert 'off[' not in t and 'was[' not in t
    open(out, 'w', encoding='utf-8').write(t)


def run(work):
    os.makedirs(work, exist_ok=True)
    arch = ['-arch', 'x86_64'] if sys.platform == 'darwin' else []
    runner(f'{work}/run_crc_fn.c')
    subprocess.run(['cc', *arch, '-O1', '-Wall', f'{work}/run_crc_fn.c', '-o', f'{work}/run_crc'], check=True)
    image = f'{here}/image/crc32_z_fn.P.bin'
    J = C.jobs()
    rows = C.call(work, image, '-', J)
    bad, moved = C.wrong(J, rows), sum(r[5] != '1' for r in rows)
    print(f'PA7 one image, {os.path.getsize(image)} bytes, nothing patched: runs {len(J)}; not zlib\'s value: {bad}; changed the buffer or the table: {moved}; '
          f'most room used (ENV, STACK bytes): {max(int(r[3]) for r in rows)}, {max(int(r[4]) for r in rows)}')
    short = [x for x in J if len(x[2])]
    R = C.call(work, image, '-', short, add=(1 << 64) - 1)           # the caller says one byte less than the buffer has
    told = sum(v[0] == 'DONE' and int(v[2]) == zlib.crc32(b[:-1], c) for (_, c, b), v in zip(short, R))
    full = sum(v[0] == 'DONE' and int(v[2]) == zlib.crc32(b, c) for (_, c, b), v in zip(short, R))
    print(f'PB4 told one byte less than the buffer has: the CRC-32 of the shorter text on {told} of {len(short)}; of the whole buffer on {full}')
    ok = bad == 0 and moved == 0 and told == len(short) and full < len(short)
    print('CRC-FN-END', 'ok' if ok else 'NOT AS PREDICTED')
    return 0 if ok else 1


if __name__ == '__main__':
    if len(sys.argv) == 4 and sys.argv[1] == 'printer':
        printer(sys.argv[2], sys.argv[3])
    elif len(sys.argv) == 3 and sys.argv[1] == 'run':
        sys.exit(run(sys.argv[2]))
    else:
        sys.exit(__doc__)
