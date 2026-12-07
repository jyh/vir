"""row 835 (PREDICTIONS-MUSL-NATIVE): the native census of musl __dn_expand, v1.1.1 (dn_expand.c, as dn_v1) against v1.1.2
(dn_expand_fixed.c, as dn_v2), both under D1 and ASan -O0, through dn_native.c. Run from object-MUSL/.
usage: python3 -I dn_census.py BUILD_DIR [--mutant clamp256|nobound]   (the binary goes to BUILD_DIR, outside the tree)
  --mutant builds dn_v2 from a MUTATED copy of dn_expand_fixed.c, to show that a class can fail:
    clamp256  the fix's clamp 254 -> 256 (the CLAMP class must vanish into AGREE)
    nobound   the fix's iteration counter removed, `for (;;)` restored (the HANG class must vanish: both versions hang)
Cases: the TARGETED list below, then a POPULATION of 600 messages drawn with seed 834 (length 1..12 over a byte palette, src
0..length, space from a list). Each case runs once per version, 1 s timeout (row 840: a run past it is re-run at 5 s before
it reads HANG; one past 5 s while ASan writes its report reads OTHER). Outcomes: `RET r #dest-sha8`, `ASAN:<kind>
<READ|WRITE> <MSG|DEST>+<offset>` (the block is found from ASan's allocation frame, the line numbers read from dn_native.c's
`/* MSG block */` and `/* DEST block */` markers; offset = M + N from "N bytes after M-byte region"), `HANG`, or `OTHER`.
Classes of a pair (v1, v2): AGREE (equal RET and dest) · OVERFLOW (v1 ASAN WRITE on DEST, v2 RET -1) · HANG (v1 HANG, v2 RET -1) ·
CLAMP (v1 RET >= 0 having changed MORE than 254 dest bytes, v2 RET -1) · BOUND (v1 RET >= 0 having changed at most 254, v2 RET -1:
the fix's iteration counter refusing a walk v1 finished) · UNEXPLAINED (anything else). rc 1 if any OTHER or UNEXPLAINED."""
import hashlib
import os
import random
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
B = sys.argv[1]
MUT = sys.argv[3] if len(sys.argv) > 3 and sys.argv[2] == '--mutant' else None


def build():
    fixed = open(os.path.join(HERE, 'dn_expand_fixed.c'), encoding='utf-8').read()
    if MUT == 'clamp256':
        assert fixed.count('space > 254 ? 254 : space') == 1
        fixed = fixed.replace('space > 254 ? 254 : space', 'space > 256 ? 256 : space')
    elif MUT == 'nobound':
        old = 'for (i=0; i < end-base; i+=2) {'
        assert fixed.count(old) == 1
        fixed = fixed.replace(old, 'for (;;) {')
    v2src = os.path.join(B, 'dn_v2.c')
    with open(v2src, 'w', encoding='utf-8') as f:
        f.write(fixed)
    cc = ['clang', '-O0', '-g', '-fsanitize=address', '-fno-omit-frame-pointer']
    subprocess.run(cc + ['-D__dn_expand=dn_v1', '-c', os.path.join(HERE, 'dn_expand.c'), '-o', os.path.join(B, 'v1.o')], check=True)
    subprocess.run(cc + ['-D__dn_expand=dn_v2', '-c', v2src, '-o', os.path.join(B, 'v2.o')], check=True)
    subprocess.run(cc + ['-o', os.path.join(B, 'dn_native'), os.path.join(HERE, 'dn_native.c'),
                         os.path.join(B, 'v1.o'), os.path.join(B, 'v2.o')], check=True)


SRC_LINES = open(os.path.join(HERE, 'dn_native.c'), encoding='utf-8').read().split('\n')
BLOCK_LINE = {i + 1: tag for i, l in enumerate(SRC_LINES) for tag in ('MSG', 'DEST') if '/* %s block */' % tag in l}
assert sorted(BLOCK_LINE.values()) == ['DEST', 'MSG'], BLOCK_LINE


# row 840 (PRICE-MUSL-DN-0B FINDING 2): a run that passes the first limit is RE-RUN at the next before it reads HANG; at load
# average 43 a slow ASan report passed 1 s and read HANG. A run that times out while ASan is writing its report reads OTHER,
# never HANG. Arm: dn_census_rule_check.py (H1-H4).
LIMITS = (1, 5)


def run(rel, msg, src, space):
    args = [os.path.join(B, 'dn_native'), rel, ','.join('%02x' % b for b in msg), str(src), str(space)]
    part = ''
    for lim in LIMITS:
        try:
            p = subprocess.run(args, capture_output=True, text=True, timeout=lim)
            break
        except subprocess.TimeoutExpired as t:   # POSIX attaches the output so far, as bytes
            part = t.stderr.decode('utf-8', 'replace') if isinstance(t.stderr, bytes) else (t.stderr or '')
    else:
        if 'AddressSanitizer' in part:
            return ('OTHER', 'timeout', 'an ASan report was being written at the %g s limit' % LIMITS[-1])
        return ('HANG',)
    if p.returncode == 0 and p.stdout.startswith('RET '):
        m = re.match(r'RET (-?\d+) DEST ?(.*)$', p.stdout.strip())   # post-pin fix: an empty dest prints `DEST ` (run 1, T10)
        return ('RET', int(m.group(1)), m.group(2))
    e = p.stderr
    k = re.search(r'ERROR: AddressSanitizer: (\S+)', e)
    if k:
        rw = re.search(r'(READ|WRITE) of size', e)
        loc = re.search(r'located (\d+) bytes (?:after|to the right of) (\d+)-byte region', e)
        alloc = e.split('allocated by thread', 1)[1] if 'allocated by thread' in e else ''
        lines = [int(x) for x in re.findall(r'dn_native\.c:(\d+)', alloc)]
        blk = BLOCK_LINE.get(lines[0], '?') if lines else '?'
        off = int(loc.group(1)) + int(loc.group(2)) if loc else -1
        return ('ASAN', k.group(1), rw.group(1) if rw else '?', blk, off)
    return ('OTHER', p.returncode, (e.strip().split('\n') or [''])[0][:80])


def show(o):
    if o[0] == 'RET':
        return 'RET %d #%s' % (o[1], hashlib.sha256(o[2].encode()).hexdigest()[:8])
    if o[0] == 'ASAN':
        return 'ASAN:%s %s %s+%d' % o[1:]
    return ' '.join(str(x) for x in o)


def changed(o, space):
    return sum(1 for h in o[2].split(',') if h and h != 'aa') if o[0] == 'RET' else 0


def classify(a, b, space):
    if a[0] == 'RET' and b[0] == 'RET' and a[1:] == b[1:]:
        return 'AGREE'
    if a[0] == 'ASAN' and a[2] == 'WRITE' and a[3] == 'DEST' and b[:2] == ('RET', -1):
        return 'OVERFLOW'
    if a[0] == 'HANG' and b[:2] == ('RET', -1):
        return 'HANG'
    if a[0] == 'RET' and a[1] >= 0 and b[:2] == ('RET', -1):
        return 'CLAMP' if changed(a, space) > 254 else 'BOUND'
    return 'UNEXPLAINED'


def label(m, c='a'):
    return [m] + [ord(c)] * m


TARGETED = [
    ('T1 overflow: two labels, 8 bytes out, space 4', [3, 0x61, 0x62, 0x63, 3, 0x64, 0x65, 0x66, 0], 0, 4),
    ('T2 hang: a pointer to itself', [0xC0, 0x00], 0, 10),
    ('T3 clamp: 256 bytes out, space 300', label(63) * 3 + label(63) + [0], 0, 300),
    ('T4 clamp: 255 bytes out, space 300', label(63) * 3 + label(62) + [0], 0, 300),
    ('T5 control: 254 bytes out, space 300', label(63) * 3 + label(61) + [0], 0, 300),
    ('T6 plain name "a"', [1, 0x61, 0], 0, 10),
    ('T7 a pointer back to "a"', [1, 0x61, 0, 0xC0, 0x00], 3, 10),
    ('T8 the empty name', [0], 0, 10),
    ('T9 src at end', [1, 0x61, 0], 3, 10),
    ('T10 space 0', [1, 0x61, 0], 0, 0),
    # post-pin addition (run 2's population read BOUND 0; constructed by hand): a pointer into its own second byte, then "a",
    # then the terminator, which v2 reaches at i = 4 = end - base, one iteration past its counter
    ('T11 BOUND by hand: pointer into itself, "a"', [0xC0, 0x01, 0x61, 0x00], 0, 10),
]


def population():
    rng = random.Random(834)
    pal = [0x00, 0x01, 0x02, 0x03, 0x61, 0x62, 0xC0, 0x40, 0x80, 0x05]
    out = []
    for i in range(600):
        n = rng.randint(1, 12)
        msg = [rng.choice(pal) for _ in range(n)]
        out.append(('P%03d' % i, msg, rng.randint(0, n), rng.choice([0, 1, 2, 3, 4, 6, 8, 300])))
    return out


def main():
    build()
    print('dn_census%s: v1 = v1.1.1 (dn_expand.c), v2 = %s' % (' --mutant ' + MUT if MUT else '',
          'a MUTANT of v1.1.2 (%s)' % MUT if MUT else 'v1.1.2 (dn_expand_fixed.c)'))
    bad = 0
    for part, cases in (('TARGETED', TARGETED), ('POPULATION', population())):
        counts = {}
        for name, msg, src, space in cases:
            a, b = run('v1', msg, src, space), run('v2', msg, src, space)
            c = classify(a, b, space)
            counts[c] = counts.get(c, 0) + 1
            bad += c == 'UNEXPLAINED' or 'OTHER' in (a[0], b[0])
            if part == 'TARGETED' or c != 'AGREE':
                print('  %-46s src=%-3d space=%-3d v1: %-34s v2: %-26s %s' % (name[:46], src, space, show(a), show(b), c))
        print('%s: %d cases; %s' % (part, len(cases), ' · '.join('%s %d' % kv for kv in sorted(counts.items()))))
    print('dn_census: UNEXPLAINED or OTHER: %d' % bad)
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
