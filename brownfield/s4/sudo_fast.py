#!/usr/bin/env python3
"""sudo_fast.py printer EMITSUDO OUT   EmitSudo.lean's text with two programs more, the fixed loop after the pass, plain and hardened, and only those two printed
sudo_fast.py run WORK DIR               the 1,003 inputs of sudo_test.py on each of them and on the program before the pass: FA12 of PREDICTIONS-FIELD-READS-ALL.md
A record is the whole line of run_sudo.c: the verdict, the number of words, the answer's two words, the room used, and every cell that changed. Exit 0 iff both programs leave
the old program's record on every input, and it is the fixed C function's, and the new one is at least twice as fast."""
import os, statistics, struct, subprocess, sys, time

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
sys.dont_write_bytecode = True
import sudo_test as S

PAIRS = (('fixed', 'fixedfast'), ('fixedj', 'fixedjfast'))


def printer(src, out):
    t = open(src, encoding='utf-8').read()
    ev = ''.join(f'#eval S4B.one "{p}"\n' for p in ('fixed', 'fixedj', 'orig', 'origchk'))
    for a, b in (('import Brownfield.S2B.X86Uv\n', 'import Brownfield.S2B.X86Uv\nimport Brownfield.FieldReads\n'),
                 ('  if which == "fixed" then', '  let pass := fun (l : WCode × Table) => (Brownfield.FR.optC l.1, Brownfield.FR.optT l.2)\n  if which == "fixedfast" then pass (lower2T Γu (eTyU size k) []) else '
                  'if which == "fixedjfast" then pass (lower2T Γuj (eTyUj size k) []) else if which == "fixed" then'),
                 (ev, '#eval S4B.one "fixedfast"\n#eval S4B.one "fixedjfast"\n')):
        assert t.count(a) == 1, (t.count(a), a[:60])
        t = t.replace(a, b)
    open(out, 'w', encoding='utf-8').write(t)


def lines(work, d, name, X, exe='run_sudo'):
    jobs = f'{work}/jobs-{exe}-{name}.bin'
    with open(jobs, 'wb') as f:
        for size, k, m in X:
            f.write(struct.pack('<QQQ', size, k, len(m)) + m)
    r = subprocess.run([f'{work}/{exe}', f'{d}/sudo-{name}.P.bin', f'{d}/sudo-{name}.sites.tsv', jobs], capture_output=True, text=True)
    assert r.returncode == 0 and len(r.stdout.splitlines()) == len(X), (r.returncode, r.stderr[:200])
    return r.stdout.splitlines()


def run(work, d):
    os.makedirs(work, exist_ok=True)
    arch = ['-arch', 'x86_64'] if sys.platform == 'darwin' else []
    src = open(f'{here}/run_sudo.c', encoding='utf-8').read()
    a = '{ alarm(10); call(); _exit(0); }'
    assert src.count(a) == 1
    open(f'{work}/rep.c', 'w', encoding='utf-8').write(src.replace(a, '{ alarm(60); for (int r = 0; r < REP; r++) call(); _exit(0); }'))
    for exe, c in (('run_sudo', [f'{here}/run_sudo.c']), ('rep1', ['-DREP=1', f'{work}/rep.c']), ('rep2000', ['-DREP=2001', f'{work}/rep.c'])):
        subprocess.run(['cc', *arch, '-O1', '-Wall', *c, '-o', f'{work}/{exe}'], check=True)
    X = list(S.inputs().values())
    ok = True
    for old, new in PAIRS:
        A, B = lines(work, d, old, X), lines(work, d, new, X)
        same = sum(x == y for x, y in zip(A, B))
        c = sum(S.same(x, r, S.c_fixed) for x, r in zip(X, S.call(work, d, new, X)))
        img = [os.path.getsize(f'{d}/sudo-{p}.P.bin') for p in (old, new)]
        print(f'FA12 {new}: the record of {old} on {same} of {len(X)} inputs; as the fixed C function on {c}; bytes of code {img[0]} and {img[1]}')
        ok &= same == c == len(X)
    long = S.packed([b'ab\\\\ cd' * 12] * 5)                       # one long call: 5 arguments of 84 bytes
    for old, new in PAIRS:
        t = {old: [], new: []}
        for _ in range(5):                                         # in turn, so that a busy moment of the machine meets both
            for p in (old, new):
                w = []
                for exe in ('rep1', 'rep2000'):
                    s = time.perf_counter()
                    r = lines(work, d, p, [long], exe)
                    w.append(time.perf_counter() - s)
                    assert r[0].startswith('DONE\t')
                t[p].append((w[1] - w[0]) / 2000 * 1e6)
        m = {p: statistics.median(v) for p, v in t.items()}
        print(f'FA12 one call on {long[0]} bytes, microseconds, the middle of 5: {old} {m[old]:.1f} ({min(t[old]):.1f} to {max(t[old]):.1f}), '
              f'{new} {m[new]:.1f} ({min(t[new]):.1f} to {max(t[new]):.1f}); {m[old] / m[new]:.2f} times')
        ok &= m[old] >= 2 * m[new]
    print('SUDO-FAST-END', 'ok' if ok else 'NOT AS PREDICTED')
    return 0 if ok else 1


if __name__ == '__main__':
    if len(sys.argv) == 4 and sys.argv[1] == 'printer':
        printer(sys.argv[2], sys.argv[3])
    elif len(sys.argv) == 4 and sys.argv[1] == 'run':
        sys.exit(run(sys.argv[2], sys.argv[3]))
    else:
        sys.exit(__doc__)
