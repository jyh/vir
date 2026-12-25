#!/usr/bin/env python3
"""sudo_own_fit_pin_check.py ROOT: row 1129, asked BEFORE the pin of PREDICTIONS-SUDO-OWN-FIT and again at the close. It reads text and builds nothing.
The twin of sudo_short_pin_check.py (row 1113) for the three mutants of this row.
(1) Each of the three mutants of attempts/SudoOwnFitReds.lean states, token for token, the sentence that its green theorem in
    Brownfield/S2B/SudoOwnFit.lean denies (`theorem X_false : ¬ SENTENCE := by` against `theorem X : SENTENCE := by`).
    Plant: a copy of the reds text with one token of the mutant's statement changed, read by the same pattern, differs.
(2) The line of each mutant's `exact`, where its error is predicted: printed as RED-LINES, for the pin to quote.
(3) The model: s4/sudo_test.py's line-by-line `c_orig` and the spec `p1out` of tools/sudo_p1_domain.py on the cells of the machine,
    `\\` NUL NUL NUL, one argument, size 2: what is written, whether an access leaves its memory, the text. Control: the cells of
    SudoShort.lean's machine, `\\` NUL `a` NUL, on which a write leaves the buffer and the text has three bytes.
usage: python3 -I -B tools/sudo_own_fit_pin_check.py ROOT     (ROOT is the brownfield directory; any cwd)
Exit 0 iff the three pairs are equal, each control differs, the file has three theorems in three namespaces, and the model says: the two
cells written are NUL and NUL, no access leaves its memory, the text is NUL and space (and the control differs in all three).
LIMITS: (1) compares tokens of the statement, not what Lean elaborates: a name that resolves differently in the two files would pass;
(2) says where an error is expected, not that it comes; it does not read a log; (3) is the C loop as Python has it, line by line, and
no machine code: `left its memory` is the model's word for an access outside `from` or outside the `size` cells of the buffer."""
import importlib.util
import os
import re
import sys

sys.dont_write_bytecode = True
root = os.path.abspath(sys.argv[1])
G = open(os.path.join(root, 'Brownfield/S2B/SudoOwnFit.lean'), encoding='utf-8').read()
R = open(os.path.join(root, 'attempts/SudoOwnFitReds.lean'), encoding='utf-8').read()
PAIRS = (('own_fit_cell', 'own_fit_cell_false'), ('own_fit_fault', 'own_fit_fault_false'), ('own_fit_right', 'own_fit_right_false'))

ok = True
for red, green in PAIRS:
    g = re.findall(r'^theorem %s : ¬ (.*?) := by$' % green, G, flags=re.S | re.M)
    r = re.findall(r'^theorem %s : (.*?) := by$' % red, R, flags=re.S | re.M)
    assert len(g) == 1 and len(r) == 1, (red, len(g), len(r))
    gt, rt = g[0].split(), r[0].split()
    same = gt == rt
    assert R.count(r[0]) == 1, red
    r2 = re.findall(r'^theorem %s : (.*?) := by$' % red, R.replace(r[0], ' '.join(rt[:-1] + [rt[-1] + "'"])), flags=re.S | re.M)
    ctl = len(r2) == 1 and gt != r2[0].split()
    print('(1) %-13s states what %-19s denies: %s (%d tokens); on a copy of the reds text with one token changed the reading differs %s' % (red, green, same, len(rt), ctl))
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
    print('(2) %-13s line %d, the last term at column %d: %s' % (red, i + 1, L[i].rindex(', ') + 2, L[i].strip()[:70]))
nt, nn = len(re.findall(r'^theorem ', R, flags=re.M)), len(re.findall(r'^namespace ', R, flags=re.M))
print('RED-LINES', ' '.join(map(str, lines)))
print('mutants in the file: %d, namespaces: %d' % (nt, nn))
ok = ok and nt == nn == len(PAIRS)


def load(n, p):
    s = importlib.util.spec_from_file_location(n, p)
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m


sys.path.insert(0, os.path.join(root, 'tools'))
st = load('st', os.path.join(root, 's4', 'sudo_test.py'))
dom = load('dom', os.path.join(root, 'tools', 'sudo_p1_domain.py'))
got = []
for name, m in (('the machine', bytes([92, 0, 0, 0])), ('control', bytes([92, 0, 97, 0]))):
    x = (2, 1, m)
    s, ans = st.c_orig(x)
    S = dom.p1out(1, list(m))
    got.append((dict(sorted(s.w.items())), s.bad, S))
    print('(3) %-11s cells %s, size 2, k 1: the caller\'s own size %s, has_bug %s, answer %d, written %s, left its memory %s, p1out %s' % (
        name, list(m), st.callers_size(x), st.has_bug(x), ans, got[-1][0], s.bad, S))
    ok = ok and st.callers_size(x) and st.has_bug(x) and ans == 1
want = ({0: 0, 1: 0}, False, [0, 32])
model = got[0] == want and all(a != b for a, b in zip(got[1], want))
print('(3) the machine as expected: %s; the control differs in all three: %s' % (got[0] == want, all(a != b for a, b in zip(got[1], want))))
ok = ok and model
print('LIMITS: (1) compares tokens of the statement, not what Lean elaborates; (2) says where an error is expected, not that it comes; (3) the C loop as Python has it, no machine code.')
print('SUDO-OWN-FIT-PIN-END', 'ok' if ok else 'NOT OK')
sys.exit(0 if ok else 1)
