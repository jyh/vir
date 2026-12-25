#!/usr/bin/env python3
"""STATUS-vir row 862 H1 (PREDICTIONS-TRIPLEH-PROBE): generate the probe's red control from Brownfield/TripleH.lean.

ONE change: `letE_ruleH`'s first premise is weakened from `TripleH` to the partial `Triple` (e₁ need not halt). Everything
else is byte-identical, so the red re-declares the module's own names by construction. The needle must occur exactly once,
and the output is opened 'x' (never over an existing file). Prints the changed line's number and both line texts, and the
1-based line and column of the first `obtain` after the change (the predicted error site: `h₁` is then not a conjunction).

usage: python3 -I tools/mk_tripleh_red.py            (writes attempts/TripleHRed.lean; refuses if it exists)
       python3 -I tools/mk_tripleh_red.py --dry      (prints only)
"""
import os
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(HERE, 'Brownfield', 'TripleH.lean')
OUT = os.path.join(HERE, 'attempts', 'TripleHRed.lean')
OLD = '(h₁ : TripleH P e₁ Q)'
NEW = '(h₁ : Triple P e₁ Q)'
SITE = 'obtain ⟨h₁t, h₁h⟩ := h₁'


def main(argv):
    dry = '--dry' in argv
    text = open(SRC, encoding='utf-8').read()
    n = text.count(OLD)
    if n != 1:
        print(f'mk_tripleh_red: REFUSED: the needle occurs {n} times in {SRC}, not 1')
        return 2
    red = text.replace(OLD, NEW)
    lines = red.split('\n')
    changed = [i for i, (a, b) in enumerate(zip(text.split('\n'), lines)) if a != b]
    if len(changed) != 1:
        print(f'mk_tripleh_red: REFUSED: {len(changed)} lines changed, not 1')
        return 3
    k = changed[0]
    print(f'changed line {k + 1}:')
    print('  old: ' + text.split('\n')[k])
    print('  new: ' + lines[k])
    sites = [i for i, l in enumerate(lines) if SITE in l and i > k]
    if not sites:
        print('mk_tripleh_red: REFUSED: no obtain site after the change')
        return 4
    s = sites[0]
    col = lines[s].index('obtain') + 1
    print(f'predicted site: line {s + 1}, column {col} (1-based; Lean prints the column 0-based: {s + 1}:{col - 1})')
    if dry:
        return 0
    with open(OUT, 'x', encoding='utf-8') as f:
        f.write(red)
    print(f'wrote {os.path.relpath(OUT, HERE)} ({len(red.encode("utf-8"))} bytes)')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
