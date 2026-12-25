#!/usr/bin/env python3
"""letite_census.py — STATUS-vir row 826 (S3a): every let-bound `ite` in a T term (`(.letE (.ite C A B) REST)` in its Code text),
classified by the ONE stage-3 rule whose pattern it meets, as the stepper tries them:
  sel   SrcSel's `srcR_sel`:  A = (.ret X), B = (.ret Y)
  pj    SrcRJ's `srcR_pj`:    A = (.ret (.const (.int 0))), B = (.letE (.ret K) (.letOp .load [(.var 0), (.const (.int (-1)))] (.ret (.const (.int 0)))))
  gc    SrcGc's `srcR_gc`:    A = (.ret (.const (.int 0))), B = (.letE (.ret K) (.letOp .load [(.var 0), I] (.ret (.const (.int 0))))), I not −1
  disp  SrcDisp's `srcR_disp` (row 826): A = L, B = (.ite C2 L L'), each L a LOAD ARM (.letE (.ret K) (.letOp .load [(.var 0), I] (.ret (.var 0))))
  NONE  no rule's pattern (a stage-3 wall: printed whole)
usage: python3 -I tools/letite_census.py TLFILE NAME        (NAME: the dispatcher body's def is `NAME_body`)
       python3 -I tools/letite_census.py --selftest
Prints one line per site (its ordinal and class) and the counts. Exit 0; 2 on a usage or parse error; the counts are the result.
LIMITS (printed with the result): syntax only, on T's untyped Code text; the TYPED instance's annotations are not read; whether a
rule's side conditions (InR of a test, the arms' own steps) hold is Lean's."""
import re
import sys


def parse(s, i=0):
    """S-expression of parentheses and brackets: a node is (kind, [children]) or a token string."""
    out = []
    while i < len(s):
        ch = s[i]
        if ch in '([':
            sub, i = parse(s, i + 1)
            out.append(('(' if ch == '(' else '[', sub))
        elif ch in ')]':
            return out, i + 1
        elif ch in ' ,\n':
            i += 1
        else:
            m = re.match(r'[^\s()\[\],]+', s[i:])
            out.append(m.group(0))
            i += m.end()
    return out, i


def head(n):
    return n[1][0] if isinstance(n, tuple) and n[0] == '(' and n[1] and isinstance(n[1][0], str) else None


def text(n):
    if isinstance(n, str):
        return n
    o, c = ('(', ')') if n[0] == '(' else ('[', ']')
    sep = ', ' if n[0] == '[' else ' '
    return o + sep.join(text(x) for x in n[1]) + c


def is_ret_const0(n):
    return text(n) == '(.ret (.const (.int 0)))'


def load_arm(n, ret):
    """(.letE (.ret K) (.letOp .load [(.var 0), I] RET)): returns I's text, or None."""
    if head(n) != '.letE' or len(n[1]) != 3 or head(n[1][1]) != '.ret':
        return None
    op = n[1][2]
    if head(op) != '.letOp' or len(op[1]) != 4 or op[1][1] != '.load':
        return None
    args = op[1][2]
    if not (isinstance(args, tuple) and args[0] == '[' and len(args[1]) == 2 and text(args[1][0]) == '(.var 0)'):
        return None
    if text(op[1][3]) != ret:
        return None
    return text(args[1][1])


def classify(a, b):
    if head(a) == '.ret' and head(b) == '.ret':
        return 'sel'
    if is_ret_const0(a):
        i = load_arm(b, '(.ret (.const (.int 0)))')
        if i == '(.const (.int (-1)))':
            return 'pj'
        if i is not None:
            return 'gc'
    if load_arm(a, '(.ret (.var 0))') is not None and head(b) == '.ite' and len(b[1]) == 4:
        if load_arm(b[1][2], '(.ret (.var 0))') is not None and load_arm(b[1][3], '(.ret (.var 0))') is not None:
            return 'disp'
    return 'NONE'


def sites(tree, acc):
    for n in tree:
        if isinstance(n, tuple):
            if head(n) == '.letE' and len(n[1]) == 3 and head(n[1][1]) == '.ite' and len(n[1][1][1]) == 4:
                acc.append(n)
            sites(n[1], acc)
    return acc


def census(body):
    tree, _ = parse(body)
    out = []
    for n in sites(tree, []):
        _, c, a, b = n[1][1][1]
        out.append((classify(a, b), n))
    return out


def report(out):
    counts = {}
    for k, (c, n) in enumerate(out, 1):
        counts[c] = counts.get(c, 0) + 1
        print('site %2d: %s' % (k, c) + ('  ' + text(n)[:400] if c == 'NONE' else ''))
    print('let-bound ite sites: %d; %s' % (len(out), ', '.join('%s %d' % (c, counts.get(c, 0))
                                                                   for c in ['sel', 'pj', 'gc', 'disp', 'NONE'])))
    print('LIMITS: syntax only, on T\'s untyped Code text; side conditions (InR of a test, the arms\' own steps) are Lean\'s.')
    return counts


def selftest():
    L = '(.letE (.ret (.var 3)) (.letOp .load [(.var 0), (.var 1)] (.ret (.var 0))))'
    F = '(.letE (.ret (.var 3)) (.letOp .load [(.var 0), (.const (.int (-1)))] (.ret (.var 0))))'
    cases = {
        'sel': '(.letE (.ite (.var 0) (.ret (.const (.int 1))) (.ret (.const (.int 2)))) (.ret (.var 0)))',
        'pj': '(.letE (.ite (.var 0) (.ret (.const (.int 0))) (.letE (.ret (.var 2)) (.letOp .load [(.var 0), (.const (.int (-1)))] (.ret (.const (.int 0)))))) (.ret (.var 0)))',
        'gc': '(.letE (.ite (.var 0) (.ret (.const (.int 0))) (.letE (.ret (.var 2)) (.letOp .load [(.var 0), (.var 4)] (.ret (.const (.int 0)))))) (.ret (.var 0)))',
        'disp': '(.letE (.ite (.var 1) %s (.ite (.var 1) %s %s)) (.ret (.var 0)))' % (L, L, F),
        'NONE': '(.letE (.ite (.var 1) %s (.ret (.const (.int 5)))) (.ret (.var 0)))' % L,
    }
    ok = 0
    for want, s in cases.items():
        got = [c for c, _ in census(s)]
        good = got == [want]
        ok += good
        print('S-%s: %s (got %s)' % (want, 'PASS' if good else 'FAIL', got))
    nested = '(.letE (.ite (.var 1) %s (.ite (.var 1) %s %s)) (.letE (.ite (.var 0) (.ret (.var 1)) (.ret (.var 2))) (.ret (.var 0))))' % (L, L, F)
    got = [c for c, _ in census(nested)]
    good = got == ['disp', 'sel']
    ok += good
    print('S-nested: %s (got %s)' % ('PASS' if good else 'FAIL', got))
    print('selftest: %d of 6' % ok)
    return 0 if ok == 6 else 1


def main(argv):
    if argv[1:] == ['--selftest']:
        return selftest()
    if len(argv) != 3:
        print('usage: letite_census.py TLFILE NAME | --selftest', file=sys.stderr)
        return 2
    s = open(argv[1], encoding='utf-8').read()
    m = re.search(r'^def %s_body : Code :=\n  (\(.*\))\n' % re.escape(argv[2]), s, re.M)
    if not m:
        print('letite_census: no body def for %s' % argv[2], file=sys.stderr)
        return 2
    report(census(m.group(1)))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
