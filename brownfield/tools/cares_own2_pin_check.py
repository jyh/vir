#!/usr/bin/env python3
"""tools/cares_own2_pin_check.py: row 1122 (PREDICTIONS-CARES-OWN-2, OX1 and OX10), asked before the pin. Reads only, no Lean.

usage: python3 -I tools/cares_own2_pin_check.py BROWNFIELD_DIR [REV]     (REV: the commit before the pin; HEAD if left out)

(1) The two Lean files that were there (CaresOwn.lean, GreenCaresOn.lean) differ from REV in COMMENTS only: with every
    `/- ... -/` block and every `--` line comment taken out, old and new are the same text.
(2) Each machine mutant of attempts/CaresOwnOffReds.lean (R4 to R7) states, token for token, the sentence that its green
    theorem in CaresOwnOnly.lean denies.
(3) The line of each mutant's expected error, read from the file: the theorem's line for a term proof (R1, R2), the line of
    `omega` (R3), the line of `exact` (R4 to R7).
Control for (1): the same comparison with one code token changed has to differ.
"""
import os
import re
import subprocess
import sys

root = sys.argv[1]
rev = sys.argv[2] if len(sys.argv) > 2 else 'HEAD'


def code(s):
    s = re.sub(r'/-.*?-/', '', s, flags=re.S)
    s = re.sub(r'--.*', '', s)
    return ' '.join(s.split())


ok = True
for p in ('Brownfield/S2B/CaresOwn.lean', 'Brownfield/GreenCaresOn.lean'):
    old = subprocess.run(['git', '-C', root, 'show', rev + ':./' + p], capture_output=True, text=True, check=True).stdout
    new = open(os.path.join(root, p)).read()
    same, moved = code(old) == code(new), old != new
    ctl = code(old) != code(new.replace('theorem', 'theorem ', 1).replace('Nat', 'Int', 1))
    print('(1) %s: text changed %s, code equal %s, %d code tokens; control (one token changed) differs %s' % (p, moved, same, len(code(new).split()), ctl))
    ok = ok and same and moved and ctl

G = open(os.path.join(root, 'Brownfield/S2B/CaresOwnOnly.lean')).read()
R = open(os.path.join(root, 'attempts/CaresOwnOffReds.lean')).read()
for red, green in (('own_kept', 'own_kept_false'), ('own_chk_ok', 'own_chk_ok_false'), ('off_zero', 'off_zero_false'), ('off_fault', 'off_fault_false')):
    g = re.findall(r'theorem %s : ¬ (.*?) := by' % green, G, flags=re.S)
    r = re.findall(r'theorem %s : (.*?) := by' % red, R, flags=re.S)
    assert len(g) == 1 and len(r) == 1, (red, len(g), len(r))
    same = ' '.join(g[0].split()) == ' '.join(r[0].split())
    print('(2) %s states what %s denies: %s (%d tokens)' % (red, green, same, len(r[0].split())))
    ok = ok and same

L = R.split('\n')
lines = []
for name, how in (('own_fits', 'thm'), ('own_last_dot', 'thm'), ('own_off_more', 'omega'), ('own_kept', 'exact'), ('own_chk_ok', 'exact'), ('off_zero', 'exact'), ('off_fault', 'exact')):
    at = [i for i, l in enumerate(L) if l.startswith('theorem %s ' % name)]
    assert len(at) == 1, name
    i = at[0]
    if how != 'thm':
        while not L[i].strip().startswith(how):
            i += 1
            assert L[i].strip() and not L[i].startswith('end '), name
    lines.append(i + 1)
    print('(3) %-13s line %d: %s' % (name, i + 1, L[i].strip()[:70]))
print('RED-LINES', ' '.join(map(str, lines)))
print('mutants in the file:', len(re.findall(r'^theorem ', R, flags=re.M)), 'namespaces:', len(re.findall(r'^namespace ', R, flags=re.M)))
print('LIMITS: (1) strips comments by two patterns, and a `--` inside a string would be taken for one; (2) compares tokens of the statement, not what Lean elaborates; (3) says where an error is expected, not that it comes.')
print('OWN2-PIN-END', 'ok' if ok else 'NOT OK')
sys.exit(0 if ok else 1)
