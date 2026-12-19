#!/usr/bin/env python3
"""steps_router.py WORK: how many instructions does the compiled router take, against the theorem's number? (PREDICTIONS-S4-ROUTER-TIME.md, RT5 to RT7)
steps_router.c interprets the committed machine code on the test's worlds and counts: the checked program on both populations, the unchecked one on the
worlds with sender and topic in [0, 4). Everything that the processor's runs recorded in the committed tables must be the same: the verdict, the registers,
the room used and every changed cell. No run may take more instructions than `S4At.router_time` says. Then the control RX4: with one byte of the checked
code changed, the records must differ. The counts are compared with the committed S4-ROUTER-STEPS.tsv. Exit 0 iff all of it holds."""
import collections, os, re, subprocess, sys
import cover_deflate as cd

here = os.path.dirname(os.path.abspath(__file__))
work = cd.work = os.path.abspath(sys.argv[1])
TABLE = f'{here}/S4-ROUTER-STEPS.tsv'
AT = open(f'{here}/RouterAt.lean', encoding='utf-8').read()


def bound(name):
    """the number in the theorem's own statement"""
    s = AT[AT.index(f'theorem {name} '):]
    n = set(re.findall(r'mm ≤ (\d+) ∧', s[:s.index(' := by\n')]))
    assert len(n) == 1, (name, n)
    return int(n.pop())


def run(img, worlds):
    r = subprocess.run([f'{work}/steps', img, worlds, '65520', '65528'], capture_output=True, text=True)
    return r.returncode, {l.split('\t')[0]: l.split('\t')[1:] for l in r.stdout.splitlines()}, r.stderr.strip()


def recorded(table):
    """{name: the columns that steps_router.c prints too}, and {name: class}"""
    rows = cd.tsv(f'{here}/{table}')[1:]
    return {r[0]: r[2:13] for r in rows}, {r[0]: r[1] for r in rows}


def main():
    os.makedirs(work, exist_ok=True)
    subprocess.run(['cc', '-O2', f'{here}/steps_router.c', '-o', f'{work}/steps'], check=True)
    for a, f in ([], 'worlds.tsv'), (['--aimed'], 'worlds-2.tsv'):
        subprocess.run([sys.executable, '-B', f'{here}/router_worlds.py', *a, f'{work}/{f}'], check=True, stdout=subprocess.DEVNULL)
    ok, rows, total = True, [['program', 'name', 'class', 'verdict', 'steps']], 0
    best = collections.defaultdict(int)
    for prog, img, worlds, table, name in (('checked', 'router', 'worlds.tsv', 'S4-ROUTER-RUN.tsv', 'router_time'),
                                           ('checked', 'router', 'worlds-2.tsv', 'S4-ROUTER-RUN-2.tsv', 'router_time'),
                                           ('unchecked', 'routeru', 'worlds.tsv', 'S4-ROUTERU-RUN.tsv', 'router_time_u')):
        native, cls = recorded(table)
        if prog == 'unchecked':                                     # only the worlds that the table has
            lines = [l for l in open(f'{work}/{worlds}') if l.split('\t')[0] in native]
            worlds = 'worlds-u.tsv'
            open(f'{work}/{worlds}', 'w').writelines(lines)
        rc, got, err = run(f'{here}/image/{img}.P.bin', f'{work}/{worlds}')
        same = sum(got.get(n, [])[:-1] == native[n] for n in native)
        steps = {n: int(r[-1]) for n, r in got.items()}
        n_max, most = bound(name), max(steps.values())
        at = min(n for n in steps if steps[n] == most)
        print(f'{prog}, {table}: {len(got)} worlds, the same record as the processor on {same} of {len(native)}; the longest takes {most} of {n_max} instructions '
              f'({100 * most / n_max:.1f} %), {at}, {got[at][0]}', f'exit {rc} {err}' if rc else '')
        ok = ok and rc == 0 and set(got) == set(native) and same == len(native) and most <= n_max
        for n in sorted(got):
            rows.append([prog, n, cls[n], got[n][0], steps[n]])
            best[prog, got[n][0]] = max(best[prog, got[n][0]], steps[n])
            total += steps[n]
    print('the longest by verdict:', ', '.join(f'{p} {v} {m}' for (p, v), m in sorted(best.items())), f'; {total} instructions in all')
    img = bytearray(open(f'{here}/image/router.P.bin', 'rb').read())
    img[img.index(b'\x0f\x8d') + 1] = 0x8c
    open(f'{work}/mutant.bin', 'wb').write(img)
    native, _ = recorded('S4-ROUTER-RUN.tsv')
    rc, got, err = run(f'{work}/mutant.bin', f'{work}/worlds.tsv')
    differ = sum(got.get(n, [])[:-1] != native[n] for n in native)
    print(f'RX4 one byte of the code changed: exit {rc} {err}; the record is another one, or missing, on {differ} of {len(native)} worlds')
    ok = ok and differ > 0
    ok = cd.keep(TABLE, rows) and ok
    print('S4-ROUTER-STEPS-END', 'ok' if ok else 'NOT OK')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
