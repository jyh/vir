#!/usr/bin/env python3
"""comments_only.py REV FILE... : is each Lean FILE at the working tree the text of `git show REV:FILE` outside its comments?

For each file both texts are read by one small scanner: block comments (`/- -/`, with `/--` and `/-!`, nested), line comments (`--` to the end of
the line) and string literals (so that a `--` inside a string opens nothing). Every character inside a comment is dropped; newlines are kept. The
file is EQUAL when the two remainders are byte-equal, DIFFERENT otherwise. Also printed: the number of lines of each text (a moved line moves every
`#print axioms` line behind it in a log), and the changed lines by number.

NOT JUDGED: the scanner is not Lean's lexer, and a non-author read (row 1156) found shapes of text that it misreads, so that a change OUTSIDE a
comment came out EQUAL. A file is refused, with no verdict, when either text holds one of them anywhere: a name in guillemets, a raw string
(`r"`, `r#"`), an interpolated string (`s!"`, `m!"`, `f!"`), `guard_msgs` (Lean TESTS the docstring before it), a character literal of a quote.

Rc 0 iff every file is EQUAL with the same number of lines. `--selftest`: three plants want DIFFERENT, DIFFERENT, EQUAL; five want NOT JUDGED.

LIMITS: it reads text, not Lean: EQUAL says that the characters outside comments are the same, not that Lean elaborates the same. A comment
removed between two tokens joins them and reads EQUAL; a docstring made a block comment reads EQUAL; a comment that changes its length on a line
that also holds code moves that code's column and reads EQUAL. A docstring is a comment here, and Lean stores it in the module's output. The
list of refused shapes is the list that one reader found, not a proof that there is no other."""
import re
import subprocess
import sys

REFUSE = [('a name in guillemets', re.compile('«')), ('a raw string', re.compile(r'''(?<![A-Za-z0-9_'.])r#*"''')),
          ('an interpolated string', re.compile(r'[a-z]!"')), ('guard_msgs', re.compile('guard_msgs')),
          ('a character literal of a quote', re.compile(r"""'\\?"'"""))]


def strip(t):
    out = []
    i, n, depth = 0, len(t), 0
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
            j = i + 1
            while j < n and t[j] != '"':
                j += 2 if t[j] == '\\' else 1
            out.append(t[i:j + 1])
            i = j + 1
        else:
            out.append(t[i])
            i += 1
    return ''.join(out), depth


def judge(old, new):
    a, da = strip(old)
    b, db = strip(new)
    la, lb = old.split('\n'), new.split('\n')
    ch = [k + 1 for k in range(min(len(la), len(lb))) if la[k] != lb[k]]
    ref = [name for name, r in REFUSE if r.search(old) or r.search(new)]
    if da or db:
        ref.append('a comment that is not closed')
    verdict = 'NOT JUDGED' if ref else ('EQUAL' if a == b else 'DIFFERENT')
    return verdict, len(la) - 1, len(lb) - 1, ch, ref


def selftest():
    base = '/-\n  A header. -/\nimport X\n\n/-- A docstring\nof two lines. -/\ntheorem t (h : a ≤ 15) : s = "--" := by\n  omega -- a note\n'
    plants = [('statement', base, base.replace('a ≤ 15', 'a < 15'), 'DIFFERENT'), ('string', base, base.replace('"--"', '"-+"'), 'DIFFERENT'),
              ('comments', base, base.replace('A header', 'Another header').replace('of two lines', 'of 2 lines').replace('a note', 'one note'), 'EQUAL')]
    for name, x, y in [('guillemets', 'theorem «a--b» : 1 = 1 := rfl\n', 'theorem «a--b» : 1 = 2 := rfl\n'),
                       ('raw string', 'def a := r"\\" ++ "x--y 1"\n', 'def a := r"\\" ++ "x--y 2"\n'),
                       ('interpolated', 'def a := s!"p {"--"} q 1"\n', 'def a := s!"p {"--"} q 2"\n'),
                       ('guard_msgs', '/-- info: 2 -/\n#guard_msgs in\n#eval 2\n', '/-- info: 3 -/\n#guard_msgs in\n#eval 2\n'),
                       ('quote char', 'def c := \'"\'\ndef d := "a" -- 1\n', 'def c := \'"\'\ndef d := "b" -- 1\n')]:
        plants.append((name, x, y, 'NOT JUDGED'))
    ok = 0
    for name, x, y, want in plants:
        got = judge(x, y)[0]
        ok += got == want
        print('selftest %-12s %s (wanted %s)' % (name, got, want))
    print('selftest: %d of %d as wanted' % (ok, len(plants)))
    return 0 if ok == len(plants) else 1


if sys.argv[1:2] == ['--selftest']:
    sys.exit(selftest())
rev, files = sys.argv[1], sys.argv[2:]
top = subprocess.run(['git', 'rev-parse', '--show-prefix'], capture_output=True, text=True, check=True).stdout.strip()
bad = 0
for f in files:
    old = subprocess.run(['git', 'show', '%s:%s%s' % (rev, top, f)], capture_output=True, check=True).stdout.decode('utf-8')
    new = open(f, encoding='utf-8').read()
    verdict, na, nb, ch, ref = judge(old, new)
    good = verdict == 'EQUAL' and na == nb
    bad += not good
    print('%-40s %s lines %d -> %d, changed lines %s%s' % (f, verdict, na, nb, ch, (' :: holds ' + '; '.join(ref)) if ref else ''))
print('files: %d, not EQUAL or with another number of lines: %d' % (len(files), bad))
sys.exit(1 if bad else 0)
