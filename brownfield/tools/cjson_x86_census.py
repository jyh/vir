#!/usr/bin/env python3
"""cjson_x86_census.py — STATUS-vir row 916 (PRICE-CJSON PC6/PC7), no Lean: what cJSON_Minify v1.7.10's hardened term
(cut_planner.PRICED `cjson_j`, Brownfield/TL_cjson_minify_mcvj.lean) carries that NO term already through the hardened x86
chain carries. It is tools/cares_whole_x86_census.py's `report` and tools/dn_x86_census.py's PARAMETERS reading, with another
SUBJECT and a population grown by two:
- THE POPULATION, derived, never typed: dn_x86_census's `population()` (the row-790 entries by construction, cares_whole_j,
  unesc_w_fixed_j) PLUS `dn_v2_j` and `dn_m2_j` (musl v1.1.2 and M2, through x86 since rows 849-858 and 873-877); each term
  refused unless it regenerates its TL file byte for byte (CP1);
- THE SUBJECT: `cjson_j`, CP1 too. Its `--void-ret` is a DECLARED DEVIATION (`ret void` read as `ret i32 0`).
The vocabulary, the NEW/MORE verdicts and the LIMITS line are cares_whole_x86_census's, printed by it.
--selftest: C1 a planted prim in the subject reads NEW; C2 the subject against a population that CONTAINS it reads 0 NEW;
C3 the subject's flags without `movechk` are refused by CP1; C4 the population is dn_x86_census's plus exactly dn_v2_j and
dn_m2_j, none from the subject's object directory; C5 a planted later PRICED entry does not enter the population; C6 the IN PLACE
reading: a data load and a store through two letE names bound to one slot read one in-place cap; through two slots, or with a
probe-named load (T's mc/mf/pzl_), none.
usage: python3 -I tools/cjson_x86_census.py [--selftest]   (any cwd)"""
import contextlib
import importlib.util
import io
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)


def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + '.py'))
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    with contextlib.redirect_stdout(io.StringIO()):
        spec.loader.exec_module(m)
    return m


DN = load('dn_x86_census')
CW, CP = DN.CW, DN.CW.CP
KEY = 'cjson_j'
X86_MUSL = ('dn_v2_j', 'dn_m2_j')   # each named in its chain's x86 RESULTS (RESULTS-DN-X86-MAIN, RESULTS-DN-M2-X86-MAIN)


def subject():
    rows = [r for r in getattr(CP, 'PRICED', []) if r[0] == KEY]
    if len(rows) != 1:
        raise SystemExit('REFUSED: cut_planner.PRICED holds %d %s entries (need exactly 1)' % (len(rows), KEY))
    return rows[0]


def population():
    return DN.population() + [DN.entry(n) for n in X86_MUSL]


def params_line(row):
    ps = DN.params(open(os.path.join(ROOT, row[3]), encoding='utf-8').read())
    return ps, DN.plain(ps)


def report(out=print):
    S = subject()
    pop = population()
    out('DECLARED (row 910): --void-ret reads `ret void` as `ret i32 0`; the term returns 0 where the C returns nothing.')
    CW.report(S, pop)
    out('PARAMETERS (dn_x86_census\'s reading: an Int parameter is OFINT when its every use is an ofInt letOp\'s operand, PLAIN')
    out('  otherwise):')
    worst = 0
    for r in pop:
        ps, pl = params_line(r)
        worst = max(worst, len(pl))
        out('  %-28s %d parameter(s), PLAIN %d' % (r[0], len(ps), len(pl)))
    ps, pl = params_line(S)
    out('SUBJECT %s: %d parameter(s) %s, PLAIN %d %s' % (S[0], len(ps), [p[0] for p in ps], len(pl), pl))
    out('PARAMS VERDICT: the subject has %d PLAIN parameter(s); the population\'s maximum is %d' % (len(pl), worst))
    out('IN PLACE (each DATA load\'s and each store\'s cap operand resolved through its letE binding to a state slot x.i or a named operand;')
    out('  a cap both LOADED and STORED is an in-place region):')
    carriers = 0
    for r in pop:
        L, St = caps(CW.build(r)[0])
        carriers += bool(L & St)
        out('  %-28s loaded %-22s stored %-22s both %s' % (r[0], sorted(L), sorted(St), sorted(L & St)))
    L, St = caps(CW.build(S)[0])
    out('SUBJECT %s: loaded %s stored %s both %s' % (S[0], sorted(L), sorted(St), sorted(L & St)))
    out('IN-PLACE VERDICT: the subject has %d in-place cap(s); %d of %d population terms have any%s' % (
        len(L & St), carriers, len(pop), ' (NEW)' if (L & St) and not carriers else ''))
    out('  LIMITS: syntax only, a cap named the same way in two blocks is one cap; Lean\'s frame reasoning is not read.')


# T's PROBE loads, by the names its constructors give them (tools/llvm2s1.py: `mc%d_%s` movechk, `mf%d_%s` movechk-formed,
# `pzl_` + x the poison join): a probe reads no data, so it never makes a region in place.
PROBE = re.compile(r'^(?:mc\d+_|mf\d+_|pzl_)')


def slot_name(o):
    k = 0
    if isinstance(o, tuple) and o and o[0] == 'fst':
        x = o[1]
        while isinstance(x, tuple) and x and x[0] == 'snd':
            k, x = k + 1, x[1]
        if x == ('var', 'x'):
            return 'x.%d' % k
    return None


def resolve(o, env):
    if isinstance(o, tuple) and o and o[0] == 'var' and o[1] in env:
        return env[o[1]]
    return slot_name(o) or ('var ' + o[1] if isinstance(o, tuple) and o and o[0] == 'var' else repr(o)[:40])


def caps(c, env=None, L=None, St=None):
    """(loaded caps, stored caps) of a term, each cap resolved through letE bindings"""
    env = {} if env is None else env
    L = set() if L is None else L
    St = set() if St is None else St
    if not isinstance(c, tuple) or not c or not isinstance(c[0], str):
        return L, St
    t = c[0]
    if t == 'letE' and len(c) == 4:
        caps(c[1], env, L, St)
        inner = dict(env)
        if isinstance(c[1], tuple) and c[1] and c[1][0] == 'ret':
            inner[c[2]] = resolve(c[1][1], env)
        caps(c[3], inner, L, St)
        return L, St
    if t == 'letOp' and len(c) == 5:
        if c[1] == 'store' or (c[1] == 'load' and not PROBE.match(c[3])):
            (L if c[1] == 'load' else St).add(resolve(c[2][0], env))
        caps(c[4], env, L, St)
        return L, St
    for x in c[1:]:
        if isinstance(x, tuple):
            caps(x, env, L, St)
        elif isinstance(x, list):
            for y in x:
                caps(y, env, L, St)
    return L, St


def selftest():
    fails = []
    S = subject()
    pop_rows = population()
    sprog, sinfo, _, _ = CW.build(S)
    pop = {r[0]: CW.vocab(*CW.build(r)[:2]) for r in pop_rows}
    planted = ('letOp', 'store', [('prim', 'zzplant', [('int', 0)])], 'pl', sprog)
    if 'opd:prim:zzplant/1' not in [r[0] for r in CW.compare(CW.vocab(planted, sinfo), pop) if r[4] == 'NEW']:
        fails.append('C1: a planted prim was not read NEW')
    subj = CW.vocab(sprog, sinfo)
    if any(r[4] == 'NEW' for r in CW.compare(subj, dict(pop, **{S[0]: subj}))):
        fails.append('C2: the subject read NEW against a population that contains it')
    flags = {k: v for k, v in S[2].items() if k != 'movechk'}
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            CW.build((S[0], S[1], flags, S[3]))
        fails.append('C3: the subject without movechk was not refused')
    except SystemExit as e:
        if 'CP1' not in str(e):
            fails.append('C3: refused for another reason: %s' % e)
    except Exception as e:  # T's own Reject: the arm did not reach CP1
        fails.append('C3: T refused before CP1 (%s: %s)' % (type(e).__name__, e))
    base = DN.population()
    names = [r[0] for r in pop_rows]
    own = os.path.dirname(S[1])
    if names != [r[0] for r in base] + list(X86_MUSL) or [r for r in pop_rows if os.path.dirname(r[1]) == own]:
        fails.append('C4: the population is not dn_x86_census\'s plus %s, or holds a term from %s' % (X86_MUSL, own))
    s3, s4 = ('fst', ('snd', ('snd', ('snd', ('var', 'x'))))), ('fst', ('snd', ('snd', ('snd', ('snd', ('var', 'x'))))))

    def fx(store_slot, lname='a'):
        return ('letE', ('ret', s3), 'cv1', ('letOp', 'load', [('var', 'cv1'), ('int', 0)], lname,
                ('letE', ('ret', store_slot), 'cv2', ('letOp', 'store', [('var', 'cv2'), ('int', 0), ('var', 'a')], 's',
                                                      ('ret', ('int', 0))))))
    one, two, probe = caps(fx(s3)), caps(fx(s4)), caps(fx(s3, 'mc6_while_body'))
    if (one[0] & one[1]) != {'x.3'} or (two[0] & two[1]) or (probe[0] & probe[1]):
        fails.append('C6: the in-place fixtures (one slot, two slots, a probe load) read %s, %s and %s' % (
            sorted(one[0] & one[1]), sorted(two[0] & two[1]), sorted(probe[0] & probe[1])))
    saved = list(getattr(CP, 'PRICED', []))
    try:
        CP.PRICED.append(('zz_planted_j', S[1], dict(S[2]), 'Brownfield/TL_zz_planted_mcvj.lean'))
        if 'zz_planted_j' in [r[0] for r in population()]:
            fails.append('C5: a planted later PRICED entry entered the population')
    finally:
        CP.PRICED[:] = saved
    for f in fails:
        print('SELFTEST FAIL', f)
    red = {f.split(':')[0] for f in fails}
    print('SELFTEST %s: %d of 6 arms' % ('PASS' if not fails else 'FAIL', 6 - len(red)))
    return 0 if not fails else 1


def main(argv):
    if '--selftest' in argv:
        return selftest()
    report()
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
