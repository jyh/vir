#!/usr/bin/env python3
"""STATUS-vir row 1027 (row 1025's read, F5): a model of StepsCheck2K's `chkK2`/`chkLet2` over the code forms two SYNTHETIC terms use,
under the real checker and three mutants, each of which changes ONE piece of `chkLet2`'s FAULT arm:
  MN  the `negIdx2 …` short-circuit is gone (a load at a negative constant is checked on as if it ran on);
  MF  a byte test's (`ite`) false side is not checked inside a let-block;
  MP  a let-block load's price check is gone.
Terms (both under the claim a + 0 x + 0 y on the full box, the words [top], the price so far 0):
  kF  a let-block whose first part tests an unknown word: the true side returns at once; the false side is a nested `letE (ret …)`
      and then a load at the constant -1, a FAULT leaf. The FAULT path is the costly one.
  kR  a let-block whose first part is a nested `letE (ret …)`, a store, a load at the constant 0 (not a FAULT), and a return:
      it walks chkLet2's other arms; no mutant should move its verdicts.
Prices are StepsRun.cost = k7/K7/TimeSim.lean's scost/ecost (no `mop` here) with s3/S3/Frame.lean's wid:
  ret o: ecost o + 13 + 6 wid o · letE: 7 · load i: ecost i + 16 · store i v: ecost i + ecost v + 20 · ite o: ecost o + 5;
  ecost (slice _ n) = 2 n, ecost (imm ws) = 2 |ws|; wid (slice _ n) = n, wid (imm ws) = |ws|.
Each variant's threshold (the least claim accepted) is found by a scan, checked monotone; the claims are every threshold and one
less; the verdict lists over them are printed, with the Lean text of each term (render), for the generator mk_k2_fault.py.
Usage (from brownfield/): python3 -I -B probes/steps2/k2fault_model.py"""
import sys

VARIANTS = ['real', 'MN', 'MF', 'MP']


def ecost(o):
    if o[0] == 'slice':
        return 2 * o[2]
    if o[0] == 'imm':
        return 2 * len(o[1])
    raise ValueError(o)


def wid(o):
    return o[2] if o[0] == 'slice' else len(o[1])


def cost(c):
    k = c[0]
    if k == 'ret':
        return ecost(c[1]) + 13 + 6 * wid(c[1])
    if k == 'letE':
        return 7
    if k == 'load':
        return ecost(c[2]) + 16
    if k == 'store':
        return ecost(c[2]) + ecost(c[3]) + 20
    if k == 'ite':
        return ecost(c[1]) + 5
    raise ValueError(c)


def evalA(rho, o):
    if o[0] == 'slice':
        return rho[o[1]:][:o[2]]
    return [('con', w) for w in o[1]]


def av(l):
    return l[0] if l else 'top'


def refine(t, v, empty):
    if v == 'top':
        return empty
    return empty if v[1] == (1 if t else 0) else True


def neg(v):
    return v != 'top' and v[0] == 'con' and v[1] < 0


def chk_let(var, a, kont, c, rho, E, s):
    k = c[0]
    if k == 'ret':
        return E or (s + cost(c) <= a and kont(evalA(rho, c[1]), E, s + cost(c)))
    if k == 'letE':
        c1, c2 = c[1], c[2]
        if E:
            return True
        if c1[0] != 'ret':
            return False
        s2 = s + 7 + cost(c1)
        return s2 <= a and chk_let(var, a, kont, c2, evalA(rho, c1[1]) + rho, E, s2)
    if k == 'load':
        _, off, i, c2 = c
        price_ok = True if var == 'MP' else s + cost(c) <= a
        short = False if var == 'MN' else neg(av(evalA(rho, i)))
        return E or (price_ok and (short or chk_let(var, a, kont, c2, ['top'] + rho, E, s + cost(c))))
    if k == 'store':
        return E or (s + cost(c) <= a and chk_let(var, a, kont, c[4], ['top', 'top'] + rho, E, s + cost(c)))
    if k == 'ite':
        _, o, c1, c2 = c
        v = av(evalA(rho, o))
        t_ok = chk_let(var, a, kont, c1, rho, refine(True, v, E), s + cost(c))
        f_ok = True if var == 'MF' else chk_let(var, a, kont, c2, rho, refine(False, v, E), s + cost(c))
        return E or (s + cost(c) <= a and t_ok and f_ok)
    raise ValueError(c)


def chk(var, a, c, rho, E, s):
    k = c[0]
    if k == 'ret':
        return E or s + cost(c) <= a
    if k == 'letE':
        c1, c2 = c[1], c[2]
        if E:
            return True
        if c1[0] == 'ret':
            s2 = s + 7 + cost(c1)
            return s2 <= a and chk(var, a, c2, evalA(rho, c1[1]) + rho, E, s2)
        return s + 7 <= a and chk_let(var, a, lambda ws, E2, s2: chk(var, a, c2, ws + rho, E2, s2), c1, rho, E, s + 7)
    if k == 'load':
        return E or (s + cost(c) <= a and chk(var, a, c[3], ['top'] + rho, E, s + cost(c)))
    if k == 'store':
        return E or (s + cost(c) <= a and chk(var, a, c[4], ['top', 'top'] + rho, E, s + cost(c)))
    if k == 'ite':
        _, o, c1, c2 = c
        v = av(evalA(rho, o))
        return E or (s + cost(c) <= a and chk(var, a, c1, rho, refine(True, v, E), s + cost(c))
                     and chk(var, a, c2, rho, refine(False, v, E), s + cost(c)))
    raise ValueError(c)


def r_opd(o):
    if o[0] == 'slice':
        return f'(.slice {o[1]} {o[2]})'
    return '(.imm [' + ', '.join(str(w) if w >= 0 else f'BitVec.ofInt 64 ({w})' for w in o[1]) + '])'


def render(c, ind=4):
    k, pad = c[0], ' ' * ind
    if k == 'ret':
        return f'(.ret {r_opd(c[1])})'
    if k == 'letE':
        return f'(.letE {render(c[1], ind + 2)}\n{pad}{render(c[2], ind + 2)})'
    if k == 'load':
        return f'(.load {c[1]} {r_opd(c[2])} {render(c[3], ind)})'
    if k == 'store':
        return f'(.store {c[1]} {r_opd(c[2])} {r_opd(c[3])} {render(c[4], ind)})'
    if k == 'ite':
        return f'(.ite {r_opd(c[1])}\n{pad}{render(c[2], ind + 2)}\n{pad}{render(c[3], ind + 2)})'
    raise ValueError(c)


TOP1 = ('slice', 0, 1)
kF = ('letE',
      ('ite', TOP1,
       ('ret', ('imm', [5])),
       ('letE', ('ret', ('imm', [1, 2, 3])), ('load', 0, ('imm', [-1]), ('ret', ('imm', [0]))))),
      ('ret', TOP1))
kR = ('letE',
      ('letE', ('ret', ('imm', [4])), ('store', 0, ('imm', [0]), TOP1, ('load', 0, ('imm', [0]), ('ret', TOP1)))),
      ('ret', TOP1))
TERMS = {'kF': kF, 'kR': kR}
RHO0 = ['top']


def threshold(var, c):
    acc = [chk(var, a, c, RHO0, False, 0) for a in range(400)]
    t = acc.index(True)
    if not all(acc[t:]) or any(acc[:t]):
        sys.exit(f'REFUSED: {var} is not monotone in the claim')
    return t


def table():
    out = {}
    for name, c in TERMS.items():
        th = {v: threshold(v, c) for v in VARIANTS}
        claims = sorted({x for t in th.values() for x in (t - 1, t)})
        lists = {v: [chk(v, a, c, RHO0, False, 0) for a in claims] for v in VARIANTS}
        out[name] = (th, claims, lists)
    return out


if __name__ == '__main__':
    for name, (th, claims, lists) in table().items():
        print(f'{name}:')
        print('  lean:', ' '.join(render(TERMS[name]).split()))
        print('  thresholds:', ', '.join(f'{v} {th[v]}' for v in VARIANTS))
        print('  claims:', claims)
        for v in VARIANTS:
            print(f'  {v:4s}', ['T' if b else 'F' for b in lists[v]])
