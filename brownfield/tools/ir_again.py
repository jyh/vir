#!/usr/bin/env python3
"""ir_again.py OUTDIR: does the clang now on this box give the committed -O0 IR again?
Every tracked *.O0.ll under brownfield/ whose .c is tracked beside it is compiled by object/CMD.txt's O0 command into OUTDIR (nothing is
written into the tree), and compared three ways: byte-equal; equal once the lines that carry the tools' own versions are masked; else DIFFERS.
Masked: `target triple`, the `producer:` string, `!llvm.ident`'s string, and the SDK Version module flag. A control edits one opcode of one new
file and must read DIFFERS. Files with no .c beside them are listed, not dropped. Exit 0 iff nothing differs, nothing failed and the control was seen.
Limits: the -O1 files are not compiled again. macOS only (Apple's headers and target)."""
import os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

B, OUT = os.path.dirname(os.path.dirname(os.path.abspath(__file__))), os.path.abspath(sys.argv[1])
os.makedirs(OUT, exist_ok=True)
tracked = subprocess.run(['git', '-C', B, 'ls-files', '.'], capture_output=True, text=True, check=True).stdout.split('\n')
S = set(tracked)
lls = [f for f in tracked if f.endswith('.O0.ll')]
MASK = [(r'^target triple = .*$', 'target triple'), (r'producer: "[^"]*"', 'producer'), (r'!\{!"Apple clang version [^"]*"\}', 'ident'),
        (r'!\{i32 2, !"SDK Version", [^}]*\}', 'sdk')]


def mask(t):
    for p, r in MASK:
        t = re.sub(p, r, t, flags=re.M)
    return t


def one(f):
    c = f[:-len('.O0.ll')] + '.c'
    if c not in S:
        return f, 'NO-C', ''
    out = os.path.join(OUT, f.replace('/', '__'))
    d = os.path.dirname(os.path.join(B, f))
    r = subprocess.run(['clang', '-O0', '-g', '-S', '-emit-llvm', '-fno-discard-value-names', '-Xclang', '-disable-O0-optnone',
                        f'-fdebug-prefix-map={d}=.', '-o', out, os.path.basename(c)], cwd=d, capture_output=True, text=True, env={**os.environ, 'PWD': d})
    if r.returncode:
        return f, 'CLANG-FAILED', (r.stderr.strip().split('\n') or [''])[0][:160]
    old, new = open(os.path.join(B, f), encoding='utf-8').read(), open(out, encoding='utf-8').read()
    if old == new:
        return f, 'BYTE-EQUAL', ''
    a, b = mask(old).split('\n'), mask(new).split('\n')
    if a == b:
        return f, 'EQUAL-BUT-VERSIONS', ''
    k = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
    n = sum(x != y for x, y in zip(a, b)) + abs(len(a) - len(b))
    return f, 'DIFFERS', f'{n} lines; first at {k + 1}: {a[k][:90] if k < len(a) else "EOF"} | {b[k][:90] if k < len(b) else "EOF"}'


with ThreadPoolExecutor(6) as ex:
    rows = list(ex.map(one, lls))
count = {}
for f, v, why in rows:
    count[v] = count.get(v, 0) + 1
    if v not in ('BYTE-EQUAL', 'EQUAL-BUT-VERSIONS'):
        print(v, f, why)
g = next((f for f, v, _ in rows if v in ('BYTE-EQUAL', 'EQUAL-BUT-VERSIONS')), None)
seen = False
if g:
    new = open(os.path.join(OUT, g.replace('/', '__')), encoding='utf-8').read()
    bad = new.replace(' = add ', ' = sub ', 1) if ' = add ' in new else new.replace(' = load ', ' = LOAD ', 1)
    seen = bad != new and mask(bad) != mask(open(os.path.join(B, g), encoding='utf-8').read())
    print('control', g, 'one opcode edited:', 'DIFFERS' if seen else 'NOT SEEN')
print('population', len(lls), 'O0 files;', ', '.join(f'{k} {n}' for k, n in sorted(count.items())))
sys.exit(0 if seen and not count.get('DIFFERS') and not count.get('CLANG-FAILED') else 1)
