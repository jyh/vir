#!/usr/bin/env python3
"""Run an assembled router on the test worlds and compare with the Lean source run (PREDICTIONS-S4-ROUTER.md).
usage: score_router.py RUN86 IMAGE.bin WORLDS.tsv EXPECTED.tsv OUT.tsv [--r4 | --not-r4] [--flip NAME]
       score_router.py --res RUN86 IMAGE.bin WORLDS.tsv OUT.tsv
EXPECTED is RouterOracle.lean's. The comparison of a world reads the verdict and every cell that changed; at DONE also the returned
capability (r13 = 2, BUF = REGION, 87); at every return rsp, and that nothing changed outside the declared memory.
--r4 keeps the worlds with sender and topic in [0, 4) (RF8); --not-r4 the others (RR5). --flip changes one expected cell (RR4).
--res runs the five worlds of RF7 at every room and compares with RF7's thresholds. rc 0 iff everything agrees."""
import subprocess, sys

REGION, FULL = 0x200200000000, (65520, 65528)
COLS = 'name verdict r13 buf0 buf1 rsp env stack buf code outside changed'.split()


def run(exe, img, worlds, env, stk):
    r = subprocess.run([exe, img, worlds, str(env), str(stk)], capture_output=True, text=True)
    assert r.returncode == 0, ('runner', r.returncode, r.stdout[-200:], r.stderr[-300:])
    return [dict(zip(COLS, l.split('\t'))) for l in r.stdout.splitlines()]


def faults(n, want, changed):
    """What is wrong with the native row n against the expected verdict and changed cells."""
    bad = []
    if n['verdict'] != want:
        bad.append(f"verdict {n['verdict']} for {want}")
    if n['changed'] != changed:
        bad.append(f"cells {n['changed']} for {changed}")
    if not n['verdict'].startswith(('DIED', 'NORETURN')) and n['rsp'] != 'ok':
        bad.append('rsp')
    if n['outside'] != 'ok':
        bad.append('outside ' + n['outside'])
    if want == 'DONE' and (n['r13'], n['buf0'], n['buf1']) != ('2', str(REGION), '87'):
        bad.append(f"result {n['r13']} {n['buf0']} {n['buf1']}")
    return bad


def res(exe, img, worlds, out):
    """RF7. A world's path: (the room below which RES, the cells written so far at each room)."""
    W = {l.split('\t')[0]: l.rstrip('\n').split('\t') for l in open(worlds)}
    tmp = out + '.worlds'
    names = ['w-trunc', 'w-magic', 'w-acl', 'w-rate', 'a-23-1-1']
    open(tmp, 'w').write(''.join('\t'.join(W[n]) + '\n' for n in names))
    c = list(map(int, W['a-23-1-1'][2].split()))
    tok = f'{83 + 2}:{c[85] - 1}'
    steps = {'w-trunc': [(8, '1:1')], 'a-23-1-1': [(144, tok), (160, '1:0,' + tok), (176, '1:0,2:24,' + tok)]}
    need = {'w-trunc': 24, 'a-23-1-1': 192}
    T, bad = [], 0
    for kind, rooms in (('env', range(0, 289, 8)), ('stack', range(16, 65, 8))):
        for room in rooms:
            for n in run(exe, img, tmp, *((room, FULL[1]) if kind == 'env' else (FULL[0], room))):
                st = steps.get(n['name'], [(144, '1:2')])
                if kind == 'env':
                    want = 'RES' if room < need.get(n['name'], 160) else 'DONE'
                    ch = ([x for lo, x in st if room >= lo] or ['-'])[-1]
                else:
                    want = 'RES' if room < 32 and n['name'] != 'w-trunc' else 'DONE'
                    ch = st[-1][1] if want == 'DONE' else '-'
                f = faults(n, want, ch)
                bad += bool(f)
                T.append([kind, str(room), n['name'], n['verdict'], n['changed'], '; '.join(f) or 'AS-PREDICTED'])
    open(out, 'w').write('room\tbytes\tname\tverdict\tchanged\tcompare\n' + ''.join('\t'.join(t) + '\n' for t in T))
    print(f'RF7 runs {len(T)}, as predicted {len(T) - bad}, RES', sum(t[3] == 'RES' for t in T))
    for k in ('env', 'stack'):
        print('  ', k, {n: min(int(t[1]) for t in T if t[0] == k and t[2] == n and t[3] == 'DONE') for n in names}, '= the least room that gives DONE')
    for t in [t for t in T if t[5] != 'AS-PREDICTED'][:6]:
        print('   ', t)
    return bad


def main(a):
    if a[0] == '--res':
        return 1 if res(*a[1:]) else 0
    flip = a[a.index('--flip') + 1] if '--flip' in a else None
    keep = {'--r4': '1', '--not-r4': '0'}.get(next((x for x in a if x in ('--r4', '--not-r4')), ''))
    exe, img, worlds, expected, out = [x for x in a if not x.startswith('--') and x != flip]
    E = [l.rstrip('\n').split('\t') for l in open(expected)]
    end, head = E.pop(), E.pop(0)
    assert end == ['END', str(len(E))] and head == 'name class want source r4 code changed'.split()
    L = [l for l in open(worlds)]
    assert [l.split('\t')[0] for l in L] == [e[0] for e in E], 'the worlds and the expected table are not the same population'
    if keep:
        L, E = [l for l, e in zip(L, E) if e[4] == keep], [e for e in E if e[4] == keep]
        worlds = out + '.worlds'
        open(worlds, 'w').writelines(L)
    N = run(exe, img, worlds, *FULL)
    assert [n['name'] for n in N] == [e[0] for e in E], 'a world was not run'
    T, dis, by = [], [], {}
    for e, n in zip(E, N):
        want = e[6]
        if e[0] == flip:
            want = '3:1' if want == '-' else want[:-1] + ('1' if want[-1] != '1' else '2')
        f = faults(n, e[2], want)
        if f:
            dis.append((e[0], f))
        by[e[1], e[2]] = by.get((e[1], e[2]), 0) + 1
        T.append([e[0], e[1]] + [n[c] for c in COLS[1:]] + [';'.join(x.split()[0] for x in f) or 'AGREE'])
    open(out, 'w').write('\t'.join(['name', 'class'] + COLS[1:] + ['compare']) + '\n' + ''.join('\t'.join(t) + '\n' for t in T))
    print(f'worlds {len(T)} agree {len(T) - len(dis)} disagree {len(dis)}')
    print('   expected, by class:', {f'{k[0]}/{k[1]}': v for k, v in sorted(by.items())})
    vs, at = {}, {c: i + 1 for i, c in enumerate(COLS) if i}  # a row of T is name, class, then COLS[1:]
    for t in T:
        k = t[at['verdict']], t[at['code']]
        vs[k] = vs.get(k, 0) + (1 if t[-1] != 'AGREE' else 0)
    print('   class w CODE:', [t[at['verdict']] + ' ' + t[at['code']] for t in T if t[1] == 'w'])
    print('   deepest', {c: max(int(t[at[c]]) for t in T) for c in ('env', 'stack', 'buf')}, '(bytes, bytes, words)')
    if dis:
        print('   first:', dis[:3])
        print('   verdict, CODE of the worlds that disagree:', {f'{k[0]} {k[1]}': v for k, v in sorted(vs.items()) if v})
    print('SCORE-END', 'NOT OK' if dis else 'ok')
    return 1 if dis else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
