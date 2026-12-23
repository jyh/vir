#!/usr/bin/env python3
"""mutants_949.py — row 949's two mutants of tools/footprint_guard.sh (PREDICTIONS-FOOTPRINT-GUARD-949 FB5, FB6).

Each mutant replaces exactly one line of the guard (refused otherwise), is written beside the guard in tools/ (so a root derived
from the guard's own location is derived as it would be), run under tools/footprint_guard_test.sh, and removed. Run from
brownfield/. Prints each mutant's test output and a verdict line against the predicted pass count.
"""
import os, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
BF = os.path.abspath(os.path.join(HERE, '..', '..'))
GUARD = os.path.join(BF, 'tools', 'footprint_guard.sh')
TEST = os.path.join(BF, 'tools', 'footprint_guard_test.sh')
MUTANTS = [
    ('nocwd', '    case "$cwd/" in "$root"/*) pid=$c; break ;; esac\n', '    pid=$c; break\n', '5 of 6'),
    ('rootoff', 'root=${FOOTPRINT_GUARD_ROOT:-$(cd "$(dirname "$0")/.." && pwd -P)}\n',
     'root=${FOOTPRINT_GUARD_ROOT:-$(cd "$(dirname "$0")" && pwd -P)}\n', '1 of 6'),
]
src = open(GUARD, encoding='utf-8').read()
bad = 0
for name, old, new, want in MUTANTS:
    if src.count(old) != 1:
        print(f'MUTANT {name} NO-APPLY (matches {src.count(old)})')
        bad += 1
        continue
    path = os.path.join(BF, 'tools', f'm949_{name}.sh')
    with open(path, 'x', encoding='utf-8') as f:
        f.write(src.replace(old, new))
    try:
        p = subprocess.run(['bash', TEST, path], cwd=BF, capture_output=True, text=True)
    finally:
        os.remove(path)
    out = p.stdout + p.stderr
    last = [l for l in out.splitlines() if l.startswith('footprint_guard_test:')]
    got = last[-1].split(': ', 1)[1].replace(' pass', '') if last else 'none'
    ok = got == want and p.returncode == 1
    bad += not ok
    print(f'=== MUTANT {name}')
    print(out.rstrip())
    print(f'MUTANT {name} rc={p.returncode} {got} (predicted {want}, rc 1) {"AS-PREDICTED" if ok else "MISS"}')
print(f'MUTANTS as predicted: {len(MUTANTS) - bad} of {len(MUTANTS)}')
sys.exit(1 if bad else 0)
