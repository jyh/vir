#!/usr/bin/env python3
"""dn_x86_census.py — STATUS-vir row 847 (PRICE-MUSL-DN-X86), no Lean: what musl v1.1.2 `__dn_expand`'s hardened term
(cut_planner.EXTRA `dn_v2_j`, Brownfield/TL_dn_expand_fixed_mcvj.lean, under row 839's flags) carries that NO term already
through the hardened x86 chain carries. It is tools/cares_whole_x86_census.py's `report` with another SUBJECT and a population
grown by two:
- THE POPULATION, derived, never typed: that tool's `population()` (cut_planner.EXTRA's row-790 entries, selected by that
  list's construction since row 848) PLUS `cares_whole_j` (through x86 since rows 799–811) PLUS `unesc_w_fixed_j` (sudo's W
  twin, through x86 since rows 825–831); each term refused unless it regenerates its TL file byte for byte (CP1);
- THE SUBJECT: `dn_v2_j`, CP1 too. B1's ASSUMED contract rides with every reading: `end` and `src` are offsets into base's
  region within its length (T's `--one-region`, not checked by T).
The vocabulary, the NEW/MORE verdicts and the LIMITS line are that tool's, printed by it.
--selftest: D1 a planted prim in the subject reads NEW; D2 the subject against a population that CONTAINS it reads 0 NEW;
D3 the subject's flags without `movechk` are refused by CP1; D4 the population holds no term from the subject's own object
directory (object-MUSL: dn_v1_j and the subject are registered for pricing, not through x86); D5 the PARAMETERS reading on
a fixture (a peel-able ofInt parameter, a tuple constant, and one parameter used both ways).
The PARAMETERS reading (after the vocabulary): each term's Int parameters, OFINT (every use an ofInt letOp's operand, which
S2B/LowerRetype's peels take off) or PLAIN; the vocabulary census cannot see it (`opd:int` counts every Int constant alike).
usage: python3 -I tools/dn_x86_census.py [--selftest]   (any cwd)"""
import contextlib
import importlib.util
import io
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + '.py'))
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    with contextlib.redirect_stdout(io.StringIO()):
        spec.loader.exec_module(m)
    return m


CW = load('cares_whole_x86_census')
KEY = 'dn_v2_j'
X86_LATER = ('cares_whole_j', 'unesc_w_fixed_j')   # each named in its row's x86 RESULTS (rows 811 and 831)


def entry(name):
    rows = [r for r in CW.CP.EXTRA if r[0] == name]
    if len(rows) != 1:
        raise SystemExit('REFUSED: cut_planner.EXTRA holds %d %s entries (need exactly 1)' % (len(rows), name))
    return rows[0]


SUBJECT = entry(KEY)


def population():
    return CW.population() + [entry(n) for n in X86_LATER]


ROOT = os.path.dirname(HERE)


def params(text):
    """The entry def's Int parameters, each classed by how the term uses it: OFINT (only as the operand of an `ofInt` letOp,
    the form S2B/LowerRetype's peels take off) or PLAIN (any other use, e.g. a `.const (.int ARG_x)` in the initial tuple).
    Read from the TL text: the binders `(ARG_x : Int)`, then every `(.const (.int ARG_x))` and how many of those are an ofInt
    letOp's operand. Returns [(name, uses, ofint_uses)]."""
    import re
    out = []
    for nm in re.findall(r'\((ARG_[A-Za-z0-9_]+) : Int\)', text):
        uses = text.count('(.const (.int %s))' % nm)
        wrapped = len(re.findall(r'\(\.letOp \(\.m \(\.ofInt \.w[0-9]+\)\) \[\(\.const \(\.int %s\)\)\]' % re.escape(nm), text))
        out.append((nm, uses, wrapped))
    return out


def plain(ps):
    return [nm for nm, uses, wrapped in ps if uses != wrapped]


def params_report(pop_rows, out=print):
    out('PARAMETERS (from each TL file\'s entry def: an Int parameter is OFINT when its every use is an ofInt letOp\'s operand,')
    out('  the form LowerRetype\'s peels take off; PLAIN otherwise):')
    worst = 0
    for r in pop_rows:
        ps = params(open(os.path.join(ROOT, r[3]), encoding='utf-8').read())
        worst = max(worst, len(plain(ps)))
        out('  %-28s %d parameter(s), PLAIN %d' % (r[0], len(ps), len(plain(ps))))
    ps = params(open(os.path.join(ROOT, SUBJECT[3]), encoding='utf-8').read())
    out('SUBJECT %s: %d parameter(s) %s, PLAIN %d %s' % (SUBJECT[0], len(ps), [p[0] for p in ps], len(plain(ps)), plain(ps)))
    out('PARAMS VERDICT: the subject has %d PLAIN parameter(s); the population\'s maximum is %d%s' % (
        len(plain(ps)), worst, ' (NEW)' if plain(ps) and not worst else ''))


def selftest():
    fails = []
    pop_rows = population()
    sprog, sinfo, _, _ = CW.build(SUBJECT)
    pop = {r[0]: CW.vocab(*CW.build(r)[:2]) for r in pop_rows}
    planted = ('letOp', 'store', [('prim', 'zzplant', [('int', 0)])], 'pl', sprog)
    if 'opd:prim:zzplant/1' not in [r[0] for r in CW.compare(CW.vocab(planted, sinfo), pop) if r[4] == 'NEW']:
        fails.append('D1: a planted prim was not read NEW')
    subj = CW.vocab(sprog, sinfo)
    if any(r[4] == 'NEW' for r in CW.compare(subj, dict(pop, **{SUBJECT[0]: subj}))):
        fails.append('D2: the subject read NEW against a population that contains it')
    flags = {k: v for k, v in SUBJECT[2].items() if k != 'movechk'}
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            CW.build((SUBJECT[0], SUBJECT[1], flags, SUBJECT[3]))
        fails.append('D3: the subject without movechk was not refused')
    except SystemExit as e:
        if 'CP1' not in str(e):
            fails.append('D3: refused for another reason: %s' % e)
    except Exception as e:  # T's own Reject: the arm did not reach CP1
        fails.append('D3: T refused before CP1 (%s: %s)' % (type(e).__name__, e))
    own = os.path.dirname(SUBJECT[1])
    mine = [r[0] for r in pop_rows if os.path.dirname(r[1]) == own]
    if mine:
        fails.append('D4: the population holds %d term(s) from the subject\'s object directory %s: %s' % (len(mine), own, mine))
    # D5 (the parameter reading): an ofInt-wrapped parameter reads OFINT, a tuple constant reads PLAIN, and one parameter used
    # both ways reads PLAIN (a peel takes off the letOp, never the tuple's copy).
    fx = ('def f (ARG_a : Int) (ARG_b : Int) (ARG_c : Int) : Code :=\n'
          '  (.letOp (.m (.ofInt .w32)) [(.const (.int ARG_a))] (.letOp (.m (.ofInt .w64)) [(.const (.int ARG_c))] '
          '(.app g (.pair (.const (.int ARG_b)) (.const (.int ARG_c))))))')
    if plain(params(fx)) != ['ARG_b', 'ARG_c']:
        fails.append('D5: the fixture read PLAIN %s, not [ARG_b, ARG_c]' % plain(params(fx)))
    for f in fails:
        print('SELFTEST FAIL', f)
    red = {f.split(':')[0] for f in fails}
    print('SELFTEST %s: %d of 5 arms' % ('PASS' if not fails else 'FAIL', 5 - len(red)))
    return 0 if not fails else 1


def main(argv):
    if '--selftest' in argv:
        return selftest()
    print('ASSUMED (B1): end and src are offsets into base\'s region within its length (T\'s --one-region; not checked by T).')
    CW.report(SUBJECT, population())
    params_report(population())
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
