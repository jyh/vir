#!/usr/bin/env python3
"""unesc_w_x86_census.py — STATUS-vir row 824 (PRICE-UNESC-W-X86), no Lean: what sudo set_cmnd's FIXED W twin's hardened term
(TL_unesc_w_fixed_mcvj.lean, under tools/mk_unesc_w_0a.py's FLAGS) carries that NO term already through the hardened x86 chain
carries. It is tools/cares_whole_x86_census.py's `report` with another SUBJECT and a population grown by one:
- THE POPULATION, derived, never typed: that tool's `population()` (cut_planner.EXTRA's row-790 entries) PLUS `cares_whole_j`
  (the whole of c-ares, through x86 since rows 799–811); each term refused unless it regenerates its TL file byte for byte (CP1);
- THE SUBJECT: the W fixed twin under W0A's FLAGS (the `--in-tag 2 --ret-heap` term every row-823 Lean file reads), CP1 too.
The vocabulary, the NEW/MORE verdicts and the LIMITS line are that tool's, printed by it.
--selftest: W1 a planted prim in the subject reads NEW; W2 the subject against a population that CONTAINS it reads 0 NEW;
W3 the subject's flags without `movechk` are refused by CP1 (T accepts that term; it is not the TL file's).
usage: python3 -I tools/unesc_w_x86_census.py [--selftest]   (any cwd)"""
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
W0A = load('mk_unesc_w_0a')
SUBJECT = ('unesc_w_fixed_j', 'object-SUDO/unescape_fixed_w.O0.ll', dict(W0A.FLAGS), 'Brownfield/TL_unesc_w_fixed_mcvj.lean')


def population():
    whole = [r for r in CW.CP.EXTRA if r[0] == 'cares_whole_j']
    if len(whole) != 1:
        raise SystemExit('REFUSED: cut_planner.EXTRA does not hold exactly one cares_whole_j entry')
    return CW.population() + whole


def selftest():
    fails = []
    pop_rows = population()
    sprog, sinfo, _, _ = CW.build(SUBJECT)
    pop = {r[0]: CW.vocab(*CW.build(r)[:2]) for r in pop_rows}
    planted = ('letOp', 'store', [('prim', 'zzplant', [('int', 0)])], 'pl', sprog)
    if 'opd:prim:zzplant/1' not in [r[0] for r in CW.compare(CW.vocab(planted, sinfo), pop) if r[4] == 'NEW']:
        fails.append('W1: a planted prim was not read NEW')
    subj = CW.vocab(sprog, sinfo)
    if any(r[4] == 'NEW' for r in CW.compare(subj, dict(pop, **{SUBJECT[0]: subj}))):
        fails.append('W2: the subject read NEW against a population that contains it')
    # W3 drops `movechk`, which T accepts (a term without the probes) but which is not the TL file's term; dropping `intag`
    # instead is refused by T itself (`ptr slot from holds 16`) before CP1 is reached, so it cannot reach this arm's axis.
    flags = {k: v for k, v in SUBJECT[2].items() if k != 'movechk'}
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            CW.build((SUBJECT[0], SUBJECT[1], flags, SUBJECT[3]))
        fails.append('W3: the subject without movechk was not refused')
    except SystemExit as e:
        if 'CP1' not in str(e):
            fails.append('W3: refused for another reason: %s' % e)
    except Exception as e:  # T's own Reject: the arm did not reach CP1
        fails.append('W3: T refused before CP1 (%s: %s)' % (type(e).__name__, e))
    for f in fails:
        print('SELFTEST FAIL', f)
    print('SELFTEST %s: %d of 3 arms' % ('PASS' if not fails else 'FAIL', 3 - len(fails)))
    return 0 if not fails else 1


def main(argv):
    if '--selftest' in argv:
        return selftest()
    CW.report(SUBJECT, population())
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
