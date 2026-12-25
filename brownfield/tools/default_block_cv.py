#!/usr/bin/env python3
"""default_block_cv.py FILE BODY — STATUS-vir row 600 stage 0b: print the DEFAULT block of a T dispatcher, as text taken from FILE.

FILE is a generated TL_*.lean; BODY names its `def BODY : Code :=`. The dispatcher is a chain of tested blocks,
`(.ite (.prim .eq [(.fst (.var 0)), (.const (.int K))]) BLOCK REST)`, and Stepper.lean's `splitN 64` reads it back the same way:
it follows REST while the test has that shape, and the first REST that is not such an `.ite` is the default. This tool walks the
same chain over the TEXT (a bracket-matching parse; spans are byte-exact) and prints that default's text verbatim, so a proof file
can state `(splitN 64 BODY).2 = <def> := rfl` with a right-hand side copied by tool, never typed.

Controls, run by --selftest: on TL_unesc_m2_mc.lean it must print GreenUnesc2.lean's `mRet` body, and on
TL_unesc_packed_fixed_mc.lean GreenUnescD6.lean's `dRet` body, byte for byte (both were committed before this tool existed).
Refuses (rc 2): no such def; an unbalanced bracket; a chain longer than 64 (splitN's fuel).
"""
import os
import re
import sys

TEST = re.compile(r'^\(\.prim \.eq \[\(\.fst \(\.var 0\)\), \(\.const \(\.int -?\d+\)\)\]\)$')
HERE = os.path.dirname(os.path.abspath(__file__))


def refuse(msg):
    print('default_block_cv: REFUSED, ' + msg, file=sys.stderr)
    sys.exit(2)


def body_text(path, body):
    src = open(path, encoding='utf-8').read()
    m = re.search(r'^def %s : Code :=\n' % re.escape(body), src, re.M)
    if not m:
        refuse('no `def %s : Code :=` in %s' % (body, path))
    rest = src[m.end():]
    end = re.search(r'^(def |end )', rest, re.M)
    return (rest[:end.start()] if end else rest).strip()


def group_end(s, i):
    """s[i] is '(' or '['; return the index just past its matching close."""
    pairs = {'(': ')', '[': ']'}
    stack = []
    for j in range(i, len(s)):
        c = s[j]
        if c in pairs:
            stack.append(pairs[c])
        elif c in ')]':
            if not stack or stack.pop() != c:
                refuse('unbalanced bracket at %d' % j)
            if not stack:
                return j + 1
    refuse('unbalanced bracket from %d' % i)


def children(s):
    """s is one parenthesized group `(HEAD c1 c2 …)`; return HEAD and the texts of its parenthesized children."""
    inner = s[1:-1]
    head = inner.split(' ', 1)[0]
    out, i = [], len(head)
    while i < len(inner):
        if inner[i] in '([':
            j = group_end(inner, i)
            out.append(inner[i:j])
            i = j
        else:
            i += 1
    return head, out


def default_of(text):
    cur = text
    for _ in range(64):
        if not cur.startswith('('):
            return cur
        head, kids = children(cur)
        if head != '.ite' or len(kids) != 3 or not TEST.match(kids[0]):
            return cur
        cur = kids[2]
    refuse('a chain longer than 64 tested blocks')


def selftest():
    bf = os.path.join(os.path.dirname(HERE), 'Brownfield')
    bad = 0
    for tl, body, green, name in (('TL_unesc_m2_mc.lean', 'tl_unesc_m2_mc_body', 'GreenUnesc2.lean', 'mRet'),
                                  ('TL_unesc_packed_fixed_mc.lean', 'tl_unesc_packed_fixed_mc_body', 'GreenUnescD6.lean', 'dRet')):
        got = default_of(body_text(os.path.join(bf, tl), body))
        m = re.search(r'^def %s : Code := (.*)$' % name, open(os.path.join(bf, green), encoding='utf-8').read(), re.M)
        want = m.group(1) if m else None
        ok = want is not None and got == want
        bad += 0 if ok else 1
        print('selftest %s vs %s.%s: %s (%d B)' % (tl, green, name, 'IDENTICAL' if ok else 'DIFFERS', len(got)))
    print('selftest: %d of 2 failed' % bad)
    return 1 if bad else 0


if __name__ == '__main__':
    a = sys.argv[1:]
    if a == ['--selftest']:
        sys.exit(selftest())
    if len(a) != 2:
        refuse('usage: default_block_cv.py FILE BODY | --selftest')
    print(default_of(body_text(a[0], a[1])))
