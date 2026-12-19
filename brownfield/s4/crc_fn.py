#!/usr/bin/env python3
"""crc_fn.py printer EMITCRC OUT   EmitCrc.lean's text for the program of `crc32_x86_fn` (S2B/FnCv.lean), whose code does not depend on crc or len
crc_fn.py run WORK              the 693 runs of crc_test.py on ONE image, nothing patched in it: PA6, PA7 and PB4 of PREDICTIONS-PARAMS.md
crc_fn.py count WORK            the same runs in the interpreter that counts, steps_crc.c, against the counts of row 994's program: PT3 of PREDICTIONS-PARAMS-STEPS.md
The runner is run_crc.c's text with four changes, made here: the image is not touched, env0 is two words lower, and crc and len are words behind the two capabilities.
Exit 0 iff every run gives zlib's value, the control gives the value of the length that it was told, and no run changed the buffer or the table."""
import os, subprocess, sys, zlib
from concurrent.futures import ThreadPoolExecutor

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



def count(work):
    """Each run's number of instructions, beside the committed one of the program that has crc and len in its code; and beside 3458 + 296 * len."""
    t = open(f'{here}/steps_crc.c', encoding='utf-8').read()
    i, j = t.index('  uint64_t off[2], was[2], t0[256], h[3];'), t.index('  if (!(f = fopen(argv[3], "r"))) return 9;\n')
    t = t[:i] + '  uint64_t t0[256], h[3]; FILE *f; (void)np;\n' + t[j:]
    t = edit(t, (('#define ENV0  (ENVLO + ROOM - 32)', '#define ENV0  (ENVLO + ROOM - 48)'),
                 ('    for (int i = 0; i < 2; i++) { memcpy(P + off[i], &arg[i], 8); ip[off[i] - 2].len = 0; }      /* the field of a 10-byte mov: decode it again */\n', ''),
                 ('*word(ENV0 + 24) = ndata;', '*word(ENV0 + 24) = ndata; *word(ENV0 + 32) = arg[0]; *word(ENV0 + 40) = arg[1];')))
    assert 'off[' not in t and 'was[' not in t
    os.makedirs(work, exist_ok=True)
    open(f'{work}/steps_fn.c', 'w', encoding='utf-8').write(t)
    subprocess.run(['cc', '-O2', '-Wall', f'{work}/steps_fn.c', '-o', f'{work}/steps_fn'], check=True)
    J, k = C.jobs(), 4
    open(f'{work}/table.txt', 'w').write(' '.join(map(str, C.TABLE)) + '\n')

    def part(i):
        with open(f'{work}/jobs{i}.bin', 'wb') as f:
            for _, crc, b in J[i::k]:
                f.write(C.struct.pack('<QQQ', crc, len(b), 0) + b)
        r = subprocess.run([f'{work}/steps_fn', f'{here}/image/crc32_z_fn.P.bin', '-', f'{work}/table.txt', f'{work}/jobs{i}.bin'], capture_output=True, text=True)
        assert r.returncode == 0, r.stderr[:200]
        return [l.split('\t') for l in r.stdout.splitlines()]
    rows = [None] * len(J)
    with ThreadPoolExecutor(k) as p:
        for i, r in enumerate(p.map(part, range(k))):
            rows[i::k] = r
    old = [l.split('\t') for l in open(f'{here}/S4-CRC-FAST-STEPS.tsv').read().splitlines()[1:]]
    assert len(old) == len(rows) == len(J) and all(int(o[1]) == len(b) for o, (_, _, b) in zip(old, J))
    same = sum(int(r[6]) == int(o[2]) for r, o in zip(rows, old))
    over = sum(int(r[6]) > 3458 + 296 * len(b) for r, (_, _, b) in zip(rows, J))
    bad = C.wrong(J, rows)
    print(f'PT3 runs {len(J)}; as many instructions as the program with crc and len in its code: {same}; above 3458 + 296 * len: {over}; not zlib\'s value: {bad}; {sum(int(r[6]) for r in rows)} instructions in all')
    ok = same == len(J) and over == 0 and bad == 0
    print('CRC-FN-COUNT-END', 'ok' if ok else 'NOT AS PREDICTED')
    return 0 if ok else 1


if __name__ == '__main__':
    if len(sys.argv) == 4 and sys.argv[1] == 'printer':
        printer(sys.argv[2], sys.argv[3])
    elif len(sys.argv) == 3 and sys.argv[1] == 'run':
        sys.exit(run(sys.argv[2]))
    elif len(sys.argv) == 3 and sys.argv[1] == 'count':
        sys.exit(count(sys.argv[2]))
    else:
        sys.exit(__doc__)
