#!/usr/bin/env python3
"""rooms.py WORK: the compiled DEFLATE at smaller rooms (PREDICTIONS-S4-DEFLATE-ROOM.md, Addendum 1). run.c gives the program 64 KiB of ENV
and of STACK. Here a copy of it with two changed lines gives er bytes of ENV and sr of STACK, by the two bounds in the control block. All 490
streams run in both readings at each pair of rooms, and each run is compared with the same run at full room, which must be the committed one.
Compares its table with the committed S4-DEFLATE-ROOMS.tsv, which must be there. Exit 0 iff the runs at full room and the table are the committed ones."""
import collections, os, subprocess, sys
import cover_deflate as cd

here = cd.here
CHANGE = [('((uint64_t *)CB)[2] = ENVLO;', '((uint64_t *)CB)[2] = ENV0 - (%d);'), ('((uint64_t *)CB)[3] = STKLO;', '((uint64_t *)CB)[3] = RSP0 - (%d);')]
ROOMS = [(328, 192), (240, 176), (328, 168), (232, 192)]


def build(name, er=None, sr=None):
    text = open(f'{here}/run.c', encoding='utf-8').read()
    for (a, b), v in zip(CHANGE, (er, sr)):
        assert text.count(a) == 1, a
        if v is not None:
            text = text.replace(a, b % v)
    open(f'{cd.work}/{name}.c', 'w', encoding='utf-8').write(text)
    arch = ['-arch', 'x86_64'] if sys.platform == 'darwin' else []
    subprocess.run(['cc', *arch, '-O1', '-Wall', f'{cd.work}/{name}.c', '-o', f'{cd.work}/{name}'], check=True)


def committed(full):
    """the runs at full room are the two committed tables' rows"""
    ok = len(full) == 980
    for path, sha in ((f'{here}/S4-RUN-1.tsv', None), (cd.SECOND, 9)):
        for r in cd.tsv(path)[1:]:
            ok = ok and full[r[0], r[2]][:5] == tuple(r[4:9]) and (sha is None or full[r[0], r[2]][5] == r[sha])
    return ok


def main():
    cd.work = os.path.abspath(sys.argv[1])
    os.makedirs(f'{cd.work}/t', exist_ok=True)
    jobs = cd.first() | cd.second()
    build('run')
    full = cd.spread('full', jobs)
    ok = committed(full)
    print('full room:', len(full), 'runs,', 'the committed ones' if ok else 'NOT the committed ones')
    rows = [('er', 'sr', 'runs', 'equal_to_full_room', 'RES', 'other')]
    for er, sr in ROOMS:
        build(f'run-{er}-{sr}', er, sr)
        got = cd.spread(f'r{er}-{sr}-', jobs, exe=f'run-{er}-{sr}')
        n = collections.Counter('equal' if got.get(k) == full[k] else 'RES' if k in got and got[k][0] == 'EXIT3' else 'other' for k in jobs)
        rows.append((er, sr, len(got), n['equal'], n['RES'], n['other']))
        print('\t'.join(map(str, rows[-1])), flush=True)
    return 0 if ok and cd.keep(f'{here}/S4-DEFLATE-ROOMS.tsv', rows) else 1


if __name__ == '__main__':
    sys.exit(main())
