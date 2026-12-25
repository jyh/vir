#!/usr/bin/env python3
"""sudo_short_pin_check.py ROOT: row 1113, asked BEFORE the pin of PREDICTIONS-SUDO-SHORT and again at the close. It reads text and builds nothing.
(1) Each of the five mutants of attempts/SudoShortReds.lean states, token for token, the sentence that its green theorem in
    Brownfield/S2B/SudoShortOnly.lean denies (`theorem X_false : ¬ SENTENCE := by` against `theorem X : SENTENCE := by`).
    Plant: a copy of the reds text with one token of the mutant's statement changed, read by the same pattern, differs.
(2) The line of each mutant's `exact`, where its error is predicted: printed as RED-LINES, for the pin to quote.
usage: python3 -I tools/sudo_short_pin_check.py ROOT     (ROOT is the brownfield directory; any cwd)
Exit 0 iff the five pairs are equal, each control differs, and the file has five theorems in five namespaces.
LIMITS: (1) compares tokens of the statement, not what Lean elaborates: a name that resolves differently in the two files would pass;
(2) says where an error is expected, not that it comes; it does not read a log."""
import os
import re
import sys

root = sys.argv[1]
G = open(os.path.join(root, 'Brownfield/S2B/SudoShortOnly.lean'), encoding='utf-8').read()
R = open(os.path.join(root, 'attempts/SudoShortReds.lean'), encoding='utf-8').read()
PAIRS = (('text_lt', 'text_lt_false'), ('short_kept', 'short_kept_false'), ('short_chk_ok', 'short_chk_ok_false'), ('fit_cell', 'fit_cell_false'), ('fit_fault', 'fit_fault_false'))

ok = True
for red, green in PAIRS:
    g = re.findall(r'^theorem %s : ¬ (.*?) := by$' % green, G, flags=re.S | re.M)
    r = re.findall(r'^theorem %s : (.*?) := by$' % red, R, flags=re.S | re.M)
    assert len(g) == 1 and len(r) == 1, (red, len(g), len(r))
    gt, rt = g[0].split(), r[0].split()
    same = gt == rt
    # the plant (row 1123; the read of row 1113, M3: the first form compared two lists in memory and could not fail): a COPY OF THE REDS TEXT with
    # one token of this statement changed is read again by the same pattern, and the comparison has to come out False on it
    assert R.count(r[0]) == 1, red
    r2 = re.findall(r'^theorem %s : (.*?) := by$' % red, R.replace(r[0], ' '.join(rt[:-1] + [rt[-1] + "'"])), flags=re.S | re.M)
    ctl = len(r2) == 1 and gt != r2[0].split()
    print('(1) %-12s states what %-18s denies: %s (%d tokens); on a copy of the reds text with one token changed the reading differs %s' % (red, green, same, len(rt), ctl))
    ok = ok and same and ctl

L = R.split('\n')
lines = []
for red, _ in PAIRS:
    at = [i for i, l in enumerate(L) if l.startswith('theorem %s ' % red)]
    assert len(at) == 1, red
    i = at[0]
    while not L[i].strip().startswith('exact'):
        i += 1
        assert L[i].strip() and not L[i].startswith('end '), red
    lines.append(i + 1)
    print('(2) %-12s line %d: %s' % (red, i + 1, L[i].strip()[:70]))
nt, nn = len(re.findall(r'^theorem ', R, flags=re.M)), len(re.findall(r'^namespace ', R, flags=re.M))
print('RED-LINES', ' '.join(map(str, lines)))
print('mutants in the file: %d, namespaces: %d' % (nt, nn))
ok = ok and nt == nn == len(PAIRS)
print('LIMITS: (1) compares tokens of the statement, not what Lean elaborates; (2) says where an error is expected, not that it comes.')
print('SUDO-SHORT-PIN-END', 'ok' if ok else 'NOT OK')
sys.exit(0 if ok else 1)
