#!/usr/bin/env python3
"""comments_only.py REV FILE... : is each Lean FILE at the working tree the text of `git show REV:FILE` outside its comments?

For each file both texts are read by one small scanner: block comments (`/- -/`, with `/--` and `/-!`, nested), line comments (`--` to the end of
the line) and string literals (so that a `--` inside a string opens nothing). Every character inside a comment is dropped; newlines are kept. The
file is EQUAL when the two remainders are byte-equal, DIFFERENT otherwise. Also printed: the number of lines of each text (a moved line moves every
`#print axioms` line behind it in a log), and the changed lines by number.

Rc 0 iff every file is EQUAL with the same number of lines. `--selftest` plants three changes in a scratch text and wants DIFFERENT, DIFFERENT, EQUAL.

LIMITS: the scanner knows no character literal: a `'"'` in code would open a string for it (it counts the `"` characters outside comments and says so
when the count is odd). It reads text, not Lean: EQUAL says that the characters outside comments are the same, not that Lean elaborates the same;
a docstring is a comment here, and Lean stores it in the module's output."""
import subprocess
import sys


def strip(t):
    out = []
    i, n, depth, quotes = 0, len(t), 0, 0
    while i < n:
        two = t[i:i + 2]
        if depth:
            if two == '/-':
                depth += 1
                i += 2
            elif two == '-/':
                depth -= 1
                i += 2
            else:
                if t[i] == '\n':
                    out.append('\n')
                i += 1
        elif two == '/-':
            depth = 1
            i += 2
        elif two == '--':
            while i < n and t[i] != '\n':
                i += 1
        elif t[i] == '"':
            quotes += 1
            j = i + 1
            while j < n and t[j] != '"':
                j += 2 if t[j] == '\\' else 1
            quotes += j < n
            out.append(t[i:j + 1])
            i = j + 1
        else:
            out.append(t[i])
            i += 1
    return ''.join(out), depth, quotes


def judge(old, new):
    a, da, qa = strip(old)
    b, db, qb = strip(new)
    la, lb = old.split('\n'), new.split('\n')
    ch = [k + 1 for k in range(min(len(la), len(lb))) if la[k] != lb[k]]
    notes = []
    if da or db:
        notes.append('a comment is not closed')
    if qa % 2 or qb % 2:
        notes.append('an odd number of string quotes')
    return (a == b and not da and not db), len(la) - 1, len(lb) - 1, ch, notes


def selftest():
    base = '/-\n  A header. -/\nimport X\n\n/-- A docstring\nof two lines. -/\ntheorem t (h : a ≤ 15) : s = "--" := by\n  omega -- a note\n'
    plants = [('statement', base.replace('a ≤ 15', 'a < 15'), False), ('string', base.replace('"--"', '"-+"'), False),
              ('comments', base.replace('A header', 'Another header').replace('of two lines', 'of 2 lines').replace('a note', 'one note'), True)]
    ok = True
    for name, t, want in plants:
        eq = judge(base, t)[0]
        ok = ok and (eq == want)
        print('selftest %-9s %s (wanted %s)' % (name, 'EQUAL' if eq else 'DIFFERENT', 'EQUAL' if want else 'DIFFERENT'))
    print('selftest: %s' % ('3 of 3 as wanted' if ok else 'FAILED'))
    return 0 if ok else 1


if sys.argv[1:2] == ['--selftest']:
    sys.exit(selftest())
rev, files = sys.argv[1], sys.argv[2:]
top = subprocess.run(['git', 'rev-parse', '--show-prefix'], capture_output=True, text=True, check=True).stdout.strip()
bad = 0
for f in files:
    old = subprocess.run(['git', 'show', '%s:%s%s' % (rev, top, f)], capture_output=True, check=True).stdout.decode('utf-8')
    new = open(f, encoding='utf-8').read()
    eq, na, nb, ch, notes = judge(old, new)
    good = eq and na == nb
    bad += not good
    print('%-40s %s lines %d -> %d, changed lines %s%s' % (f, 'EQUAL' if eq else 'DIFFERENT', na, nb, ch, (' :: ' + '; '.join(notes)) if notes else ''))
print('files: %d, not EQUAL or with another number of lines: %d' % (len(files), bad))
sys.exit(1 if bad else 0)
