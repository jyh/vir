#!/usr/bin/env python3
"""cares_pointer_places.py: through which value of the loop's argument each load and store of the c-ares name writer goes (rows 1085 and 1089, PRICE-CARES-NAME.md).

usage: python3 -I -B tools/cares_pointer_places.py [--selftest]      (any cwd; writes nothing)      under a second

It reads the term out of Brownfield/TL_cares_encode_mcv.lean and follows every variable through its binders to a projection of the loop's argument: a tag and ten values, eleven places. The buffer's pointer is handed over in place 7 and the name's in place 8.
Exit 0 iff all 6 stores go through place 7, of the 23 loads 20 go through place 8 and 3 through place 7, no code names `alloc` or `free`, and each of the 55 calls calls the loop itself and hands places 7 and 8 on as they are.
--selftest: one store sent through place 8, and one call with the two places exchanged, each have to be seen.
LIMITS: a reading of the text by this script. The proof that no store goes through the name's pointer is `wv_ck` of Brownfield/S2B/CaresName.lean, run by the kernel on the term itself; that every store goes through place 7 is read here only.
"""
import collections
import os
import re
import sys

FILE = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'Brownfield', 'TL_cares_encode_mcv.lean')
GOOD = {'store 7': 6, 'load 8': 20, 'load 7': 3, 'call self 7 8 of 11': 55}


def term():
    s = open(FILE).read()
    i = s.index(':=', s.index('def tl_cares_encode_mcv_body')) + 2
    tok = re.findall(r'[()\[\]]|[^\s()\[\],]+', s[i:s.index('\ndef ', i)])
    stack = [[]]
    for x in tok:
        if x in '([':
            stack.append([])
        elif x in ')]':
            e = stack.pop()
            stack[-1].append(e)
        else:
            stack[-1].append(x)
    assert len(stack) == 1 and len(stack[0]) == 1, 'the term did not parse'
    return stack[0][0]


def value(e, env):
    """('self',), ('arg', the projections) or None"""
    if e[0] == '.var':
        return env[int(e[1])]
    if e[0] in ('.fst', '.snd'):
        v = value(e[1], env)
        return ('arg', v[1] + e[0][1]) if v and v[0] == 'arg' else None
    return None


def place(v):
    if not v or v[0] != 'arg' or not re.fullmatch('s*f', v[1]):
        return '?'
    return str(len(v[1]))


def read(t):
    C = collections.Counter()

    def walk(e, env):
        h = e[0]
        if h == '.ite':
            walk(e[2], env)
            walk(e[3], env)
        elif h == '.letE':
            bare = e[1][0] == '.ret'
            if not bare:
                walk(e[1], env)
            walk(e[2], [value(e[1][1], env) if bare else None] + env)
        elif h == '.letOp':
            if e[1] in ('.load', '.store'):
                C['%s %s' % (e[1][1:], place(value(e[2][0], env)))] += 1
            elif isinstance(e[1], str):
                C[e[1][1:]] += 1
            walk(e[3], [None] + env)
        elif h == '.app':
            xs, x = [], e[2]
            while x[0] == '.pair':
                xs.append(x[1])
                x = x[2]
            xs.append(x)
            f = value(e[1], env)
            C['call %s %s %s of %d' % (f[0] if f else '?', place(value(xs[6], env)), place(value(xs[7], env)), len(xs))] += 1
        elif h != '.ret':
            raise SystemExit('a code that this script does not know: %s' % h)
    walk(t, [('arg', ''), ('self',)])
    return dict(C)


def find(e, p):
    """the first sub-term that p holds of"""
    if isinstance(e, list):
        if p(e):
            return e
        for x in e:
            r = find(x, p)
            if r is not None:
                return r
    return None


def selftest():
    t = term()
    e = find(t, lambda e: e[0] == '.letE' and e[1][0] == '.ret' and e[2][0] == '.letOp' and e[2][1] == '.store')
    e[1][1] = ['.fst', ['.snd', e[1][1][1]]]
    a = read(t)
    t = term()
    x = find(t, lambda e: e[0] == '.app')[2]
    for _ in range(6):
        x = x[2]
    x[1], x[2][1] = x[2][1], x[1]
    b = read(t)
    ok = a == dict(GOOD, **{'store 7': 5, 'store 8': 1}) and b == dict(GOOD, **{'call self 7 8 of 11': 54, 'call self 8 7 of 11': 1})
    print('one store through place 8: %s\none call with the two exchanged: %s' % (a, b))
    print('CARES-PLACES-SELFTEST-END', 'ok' if ok else 'NOT SEEN')
    return 0 if ok else 1


if __name__ == '__main__':
    if sys.argv[1:] == ['--selftest']:
        sys.exit(selftest())
    if len(sys.argv) != 1:
        sys.exit(__doc__)
    C = read(term())
    print(', '.join('%s: %d' % x for x in sorted(C.items())))
    print('CARES-PLACES-END', 'ok' if C == GOOD else 'NOT AS SAID')
    sys.exit(0 if C == GOOD else 1)
