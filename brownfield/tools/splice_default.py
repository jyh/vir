#!/usr/bin/env python3
"""splice_default.py FILE BODYNAME LASTTAG — print the default Code of T's dispatcher chain, taken mechanically from a generated file.

T's dispatcher `BODYNAME` is `(.ite (eq tag 0) B0 (.ite (eq tag 1) B1 … (.ite (eq tag LASTTAG) B_LASTTAG DEFAULT)…))`. This prints
DEFAULT's text byte for byte, so a proof file's `xRet` is spliced, never typed (stage 1's lesson: two hand-copied terms had paren
slips). It refuses (rc 2) when the LASTTAG test is not found exactly once or when parentheses do not balance."""
import sys


def sexpr_end(s, i):
    """s[i] == '('; return the index one past its matching ')'."""
    assert s[i] == '(', (i, s[i:i + 20])
    depth = 0
    for j in range(i, len(s)):
        if s[j] == '(':
            depth += 1
        elif s[j] == ')':
            depth -= 1
            if depth == 0:
                return j + 1
    raise ValueError('unbalanced')


def main(argv):
    f, name, last = argv[1], argv[2], int(argv[3])
    s = open(f, encoding='utf-8').read()
    start = s.index('def %s : Code :=' % name)
    test = '(.ite (.prim .eq [(.fst (.var 0)), (.const (.int %d))])' % last
    n = s.count(test, start)
    if n != 1:
        print('splice_default: REFUSED, the tag-%d test occurs %d times' % (last, n), file=sys.stderr)
        return 2
    p = s.index(test, start) + len(test)
    while s[p] == ' ':
        p += 1
    p = sexpr_end(s, p)          # the LASTTAG block
    while s[p] == ' ':
        p += 1
    q = sexpr_end(s, p)          # the default
    print(s[p:q])
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
