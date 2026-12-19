#!/usr/bin/env python3
"""steps.py WORK: how many instructions does the compiled DEFLATE take, against the theorem's numbers? (PREDICTIONS-S4-DEFLATE-TIME.md, TM6, TM7 and TM9)
steps.c interprets the committed machine code on all 490 streams, in both readings, and counts. Its verdict, output length and reason must be
the processor's, which the committed tables S4-RUN-1.tsv and S4-RUN-2.tsv record, and the output's hash too, which the second table has. Then no turn of the loop may take more instructions than its mode's
price, and no run more than the bounds of `S4D.deflate_time` and `S4D.deflate_time_phases`. One more stream, made here, is as bad as the author could
make it: empty blocks with fixed codes, 10 bits each, for which the program builds its tables again each time. The counts are
compared with the committed S4-DEFLATE-STEPS.tsv. Exit 0 iff all of it holds."""
import hashlib, math, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
import cover_deflate as cd

here = os.path.dirname(os.path.abspath(__file__))
work = cd.work = os.path.abspath(sys.argv[1])
os.makedirs(f'{work}/out', exist_ok=True)
TABLE = f'{here}/S4-DEFLATE-STEPS.tsv'
# the numbers are read from the theorems' own statements
AT = open(f'{here}/DeflateAt.lean', encoding='utf-8').read()
m = re.search(r'theorem deflate_time .*?n ≤ (\d+) \* \((\d+) \* \((\d+) \+ 8 \* bs\.size \+ om\) \+ 1\)', AT, re.S)
PER_TURN, W, TBL = map(int, m.groups())
m = re.search(r'theorem deflate_time_phases .*?n ≤ (\d+) \* (\d+) \+ (\d+) \* \((\d+) \* \(8 \* bs\.size \+ om\) \+ 2\)', AT, re.S)
assert (TBL, PER_TURN, W) == (int(m[1]), int(m[2]), int(m[4]))
OTHER = int(m[3])


def bounds(n, om):
    return PER_TURN * (W * (TBL + 8 * n + om) + 1), TBL * PER_TURN + OTHER * (W * (8 * n + om) + 2)


def turns2(n, om):
    """the turns of the second bound: TBL at the first price, then W (8 n + OUTMAX) + 2 at the second"""
    return TBL + W * (8 * n + om) + 2


def down(x):
    """x to two places, rounded down, so that `at least` is true of what is printed (a non-author read of #174, F3 and F4)"""
    return f'{math.floor(x * 100) / 100:.2f}'


def empty_blocks(k):
    """k blocks of type 1 with nothing in them, the last one final"""
    v = sum((2 | (i == k - 1)) << 10 * i for i in range(k))      # BFINAL, then 01 from its low bit; the end-of-block code is seven zeros
    return v.to_bytes((10 * k + 7) // 8, 'little')


def run(chunk):
    k, lines = chunk
    open(f'{work}/j{k}', 'w').writelines(lines)
    r = subprocess.run([f'{work}/steps', f'{here}/image/deflate.P.bin', f'{here}/image/deflate.H.bin', f'{work}/out', f'{work}/j{k}'], capture_output=True, text=True)
    if r.returncode:
        sys.exit(f'steps.c: exit {r.returncode}: {r.stderr.strip()}')
    return [l.split('\t') for l in r.stdout.splitlines()]


def main():
    subprocess.run(['cc', '-O2', f'{here}/steps.c', '-o', f'{work}/steps'], check=True)
    jobs = cd.first() | cd.second()
    names = sorted(jobs, key=lambda k: -os.path.getsize(jobs[k].split('\t')[1]))
    chunks = [(i, [jobs[k] for k in names[i::60]]) for i in range(60)]
    with ThreadPoolExecutor(cd.WIDE) as e:
        got = {(r[0], r[1]): r for rows in e.map(run, chunks) for r in rows}
    native = {(r[0], r[2]): (r[4], r[5], r[6], None) for r in cd.tsv(f'{here}/S4-RUN-1.tsv')[1:]}
    native |= {(r[0], r[2]): (r[4], r[5], r[6], r[9]) for r in cd.tsv(f'{here}/S4-RUN-2.tsv')[1:]}
    ok = set(got) == set(native) == set(jobs)
    print(f'runs {len(got)}, recorded on the processor {len(native)}')
    rows, agree, worst, ratio, modes, total = [['name', 'lit', 'n', 'OUTMAX', 'turns', 'steps', 'longest', 'in_mode']], 0, (0, ''), [], {}, 0
    tratio = []
    for k in sorted(got):
        r, (v, ln, why, sha) = got[k], native[k]
        _, path, _, om = jobs[k].rstrip('\n').split('\t')
        n, om, turns, steps = os.path.getsize(path), int(om), int(r[5]), int(r[6])
        here_sha = hashlib.sha256(open(f'{work}/out/{k[0]}.{k[1]}.bin', 'rb').read()).hexdigest() if r[2] == 'DONE' else '-'
        agree += (r[2], r[3], r[4]) == (v, ln, why) and sha in (None, here_sha)
        per = [tuple(map(int, x.split(':'))) for x in r[7:]]
        for md, c, t in per:
            modes[md] = max(modes.get(md, 0), t)
        long, at = max((t, md) for md, _, t in per)
        worst = max(worst, (long, k[0]))
        one, two = bounds(n, om)
        ratio.append((one / steps, two / steps, k[0]))
        tratio.append((turns2(n, om) / turns, k[0]))
        total += steps
        ok = ok and steps <= min(one, two) and turns <= W * (TBL + 8 * n + om) + 1
        rows.append([*k, n, om, turns, steps, long, at])
    hashed = sum(v[3] not in (None, '-') for v in native.values())
    print(f'the same verdict, length and reason, and for {hashed} of them the same output: {agree} of {len(got)}; instructions {total}')
    print(f'TM6 the longest turn: {worst[0]} of {PER_TURN} instructions ({100 * worst[0] / PER_TURN:.1f} %), in {worst[1]}')
    print('   by mode:', ' '.join(f'{md}:{t}' for md, t in sorted(modes.items())))
    other = max(t for md, t in modes.items() if md)
    print(f'    the longest turn outside mode 0: {other} of {OTHER} ({100 * other / OTHER:.1f} %)')
    one, two = min(ratio), min(ratio, key=lambda x: x[1])
    print(f'TM7 the first bound is at least {one[0]:.0f} times the count ({one[2]}); TM9 the second, {two[1]:.1f} times ({two[2]})')
    ok = ok and agree == len(got) == 980 and worst[0] <= PER_TURN and other <= OTHER
    d = empty_blocks(800)
    open(f'{work}/empty.in', 'wb').write(d)
    e = run(('x', [f'empty-blocks\t{work}/empty.in\t0\t0\n']))[0]
    print(f'800 empty blocks in {len(d)} bytes: {e[2]}, {e[5]} turns, {e[6]} instructions; the second bound is {bounds(len(d), 0)[1] / int(e[6]):.0f} times that')
    tt = min(tratio)
    print(f'the second bound to two places, rounded down: its turns at least {down(tt[0])} times the count ({tt[1]}), its instructions at least '
          f'{down(two[1])} times ({two[2]}); on the 800 empty blocks, its turns {down(turns2(len(d), 0) / int(e[5]))} times and its instructions '
          f'{down(bounds(len(d), 0)[1] / int(e[6]))} times')
    ok = ok and e[2:4] == ['DONE', '0'] and int(e[6]) <= min(bounds(len(d), 0))
    ok = cd.keep(TABLE, rows) and ok
    print('S4-STEPS-END', 'ok' if ok else 'NOT OK')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
