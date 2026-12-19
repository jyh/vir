#!/usr/bin/env python3
"""RR6 and RF11 (PREDICTIONS-S4-ROUTER.md, Addendum 1). usage: reds_loader.py RUN86 WORKDIR [loader|router|routeru]...
loader  build run_router.c with one field of the start state wrong, and count the rows that differ in the population run and in the
        room run. router, routeru  put a breakpoint on each instruction of that image in turn: it runs if some world then dies at it
        (SIGTRAP). With no third argument, all three.
Reads out/worlds.tsv, out/*.tsv (the listings, for the instruction starts) and the images. At most 3 at a time."""
import os, platform, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
run86, work = sys.argv[1:3]
what = sys.argv[3:] or ['loader', 'router', 'routeru']
os.makedirs(work, exist_ok=True)
worlds, expected = f'{here}/out/worlds.tsv', f'{here}/S4-ROUTER-EXPECTED.tsv'
CC = ['cc', '-O1', '-Wall'] + (['-arch', 'x86_64'] if platform.system() == 'Darwin' else [])
E = [l.rstrip('\n').split('\t') for l in open(expected)][1:-1]
DONE = sum(e[2] == 'DONE' for e in E)
RES = [l.rstrip('\n').split('\t') for l in open(f'{here}/S4-ROUTER-RES.tsv')][1:]
NRES = {k: sum(t[0] == k and t[3] == 'RES' for t in RES) for k in ('env', 'stack')}


def image(p):
    return next(f for f in (f'{here}/out/{p}.P.bin', f'{here}/image/{p}.P.bin') if os.path.exists(f))


def sh(*a):
    return subprocess.run(a, capture_output=True, text=True)


#        name, the field, rows that differ in the population run and in the room run: (exactly | at least, n)
MUT = [('envLo = 0', 'AT_ENVLO=0', ('=', 0), ('=', NRES['env'])),
       ('stkLo = 0', 'AT_STKLO=0', ('=', 0), ('=', NRES['stack'])),
       ('r12 - 8', 'AT_R12=(ENV0-8)', ('=', len(E)), ('=', len(RES))),
       ('rsp - 8', 'AT_RSP=RSP0', ('=', len(E)), ('>', 1)),
       ('r14 + 8', 'AT_R14=(BUF+8)', ('>', DONE), ('>', 1)),
       ('rbx + 8', 'AT_RBX=(CB+8)', ('=', len(E)), ('=', len(RES))),
       ('base + 8', 'AT_CAPBASE=(REGION+8)', ('>', DONE), ('>', 1)),
       ('length 86', 'AT_CAPLEN=86', ('>', DONE), ('>', 1)),
       ('length 88', 'AT_CAPLEN=88', ('>', DONE), ('>', 1))]


def loader(i):
    name, field, wp, wr = MUT[i]
    exe = f'{work}/run-m{i}'
    r = sh(*CC, f'-D{field}', f'{here}/run_router.c', '-o', exe)
    assert r.returncode == 0, r.stderr[-400:]
    r = sh(sys.executable, f'{here}/score_router.py', exe, image('router'), worlds, expected, f'{work}/m{i}.tsv')
    p = int(re.search(r'disagree (\d+)', r.stdout).group(1))
    r = sh(sys.executable, f'{here}/score_router.py', '--res', exe, image('router'), worlds, f'{work}/m{i}-res.tsv')
    a, b = map(int, re.search(r'runs (\d+), as predicted (\d+)', r.stdout).groups())
    OP = {'=': 'exactly', '>': 'at least'}
    good = all(n == k if op == '=' else n >= k for n, (op, k) in ((p, wp), (a - b, wr)))
    return good, f'{name:10} population {p:5} of {len(E)} (predicted {OP[wp[0]]} {wp[1]}) · rooms {a - b:3} of {a} (predicted {OP[wr[0]]} {wr[1]})'


def starts(p):
    L = [l.split('\t') for l in open(f'{here}/out/{p}.tsv', encoding='utf-8') if l.startswith('P\t')]
    return [int(l[1]) - int(L[0][1]) for l in L]


def dies(p, off, tag, wfile, room=('65520', '65528')):
    b = bytearray(open(image(p), 'rb').read())
    b[off] = 0xcc
    f = f'{work}/{tag}.bin'
    open(f, 'wb').write(b)
    r = sh(run86, f, wfile, *room)
    assert r.returncode == 0, r.stderr[-300:]
    return '\tDIED5\t' in r.stdout


def runs(p, keep):
    """(instructions, those that run in the population, those that run only in the room run)"""
    W = [l for l, e in zip(open(worlds), E) if keep(e)]
    full, few = f'{work}/{p}.full', f'{work}/{p}.few'
    open(full, 'w').writelines(W)
    seen, pick = set(), []          # first one world for each (verdict, CODE), which is fast; the rest of the instructions get all worlds
    for l, e in zip(W, (e for e in E if keep(e))):
        key = (e[2], e[5] if e[2] == 'DONE' else '')
        if key not in seen:
            seen.add(key)
            pick.append(l)
    open(few, 'w').writelines(pick)
    O = starts(p)
    with ThreadPoolExecutor(3) as ex:
        a = list(ex.map(lambda k: dies(p, O[k], f'{p}-{k % 3}-{k}', few), range(len(O))))
        rest = [k for k in range(len(O)) if not a[k]]
        b = dict(zip(rest, ex.map(lambda k: dies(p, O[k], f'{p}-{k}', full), rest)))
    left = [k for k in rest if not b[k]]
    res = [k for k in left if dies(p, O[k], f'{p}-r', few, ('0', '65528'))]
    for k in range(len(O)):
        for f in (f'{work}/{p}-{k % 3}-{k}.bin', f'{work}/{p}-{k}.bin'):
            if os.path.exists(f):
                os.remove(f)
    return len(O), len(O) - len(left), left, res


ok = True
if 'loader' in what:
    with ThreadPoolExecutor(3) as ex:
        for good, text in ex.map(loader, range(len(MUT))):
            ok &= good
            print('RR6', 'as predicted ' if good else 'NOT PREDICTED', text)
for p, keep, want in (('router', lambda e: True, (731, 727, 4)), ('routeru', lambda e: e[4] == '1', (651, 643, None))):
    if p in what:
        n, run, left, res = runs(p, keep)
        good = (n, run) == want[:2] and (want[2] is None or len(res) == want[2])
        ok &= good
        print('RF11', 'as predicted ' if good else 'NOT PREDICTED', f'{p}: {run} of {n} run in the population; not: instructions {left}; of those, {len(res)} run with no ENV room')
print('LOADER-END', 'ok' if ok else 'NOT OK')
sys.exit(0 if ok else 1)
