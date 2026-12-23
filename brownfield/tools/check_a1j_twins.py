#!/usr/bin/env python3
"""check_a1j_twins.py — STATUS-vir row 765 (PREDICTIONS-CARES-A1-J AJ3): each hardened A1 claim has EXACTLY its plain twin's
explicit binders, name and type (whitespace-normalised), plus ONE `hbyte` binder, LAST. Reuses tools/mk_item5_j.py's statement
and binder parsers (loaded by path), never a second parser.

usage: python3 -I tools/check_a1j_twins.py [FILE]   (run from brownfield/; FILE defaults to Brownfield/GreenCaresA1J.lean)
       python3 -I tools/check_a1j_twins.py --selftest [FILE]   (a planted extra binder and a moved hbyte must each FAIL)
Prints one line per pair and `check_a1j_twins: N/N` ; rc 0 iff every pair holds."""
import importlib.util
import os
import re
import sys

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('mk_item5_j', os.path.join(here, 'mk_item5_j.py'))
M = importlib.util.module_from_spec(spec)
spec.loader.exec_module(M)

PAIRS = [('Brownfield/GreenCaresCountA1V.lean', 'cares_count_a1_value', 'cares_count_a1_cvj_value'),
         ('Brownfield/GreenCaresVersionsA1.lean', 'cares_versions_a1', 'cares_versions_a1_j')]


def groups(st):
    """[(names, type)] of the explicit `( … : … )` groups before the result colon, whitespace-normalised."""
    out, k, end = [], st.index('('), M.result_colon(st)
    while k < end:
        if st[k] == '(':
            e = M.match_close(st, k)
            names, ty = st[k + 1:e - 1].split(':', 1)
            out.append((' '.join(names.split()), ' '.join(ty.split())))
            k = e
        else:
            k += 1
    return out


def check(plain_text, plain_name, hard_text, hard_name):
    _, _, ps = M.statement(plain_text, plain_name)
    _, _, hs = M.statement(hard_text, hard_name)
    gp, gh = groups(ps), groups(hs)
    if not gh or gh[-1][0] != 'hbyte' or sum(1 for n, _ in gh if 'hbyte' in n.split()) != 1:
        return False, 'hbyte is not exactly one LAST binder'
    if gh[:-1] != gp:
        diff = [(a, b) for a, b in zip(gp, gh[:-1]) if a != b] or ('lengths', len(gp), len(gh) - 1)
        return False, 'binders differ: %r' % (diff,)
    return True, '%d plain binders + hbyte' % len(gp)


def main(argv):
    if '--selftest' in argv:
        rest = [a for a in argv[1:] if a != '--selftest']
        hard = open(rest[0] if rest else 'Brownfield/GreenCaresA1J.lean', encoding='utf-8').read()
        plain = open(PAIRS[0][0], encoding='utf-8').read()
        ok0, _ = check(plain, PAIRS[0][1], hard, PAIRS[0][2])
        m1 = hard.replace('(hK : cntA1 name fn z < 2 ^ 31)\n    (hbyte', '(hK : cntA1 name fn z < 2 ^ 31) (hX : True)\n    (hbyte', 1)
        m2 = re.sub(r"(theorem cares_count_a1_cvj_value \(name z : Int\) \(Ln : Nat\) \(fn : Int → Int\))",
                    r"\1 (hbyte : ∀ j, 0 ≤ j → j < (Ln : Int) → 0 ≤ fn (name + j) ∧ fn (name + j) ≤ 255)", hard, count=1)
        m2 = m2.replace("\n    (hbyte : ∀ j, 0 ≤ j → j < (Ln : Int) → 0 ≤ fn (name + j) ∧ fn (name + j) ≤ 255) :\n    Triple (RegionAt name Ln fn) (eKA1j'",
                        " :\n    Triple (RegionAt name Ln fn) (eKA1j'", 1)
        r1, _ = check(plain, PAIRS[0][1], m1, PAIRS[0][2])
        r2, _ = check(plain, PAIRS[0][1], m2, PAIRS[0][2])
        planted = m1 != hard and m2 != hard
        res = ok0 and planted and not r1 and not r2
        print('check_a1j_twins --selftest: green %s; planted-extra FAILS %s; moved-hbyte FAILS %s; plants applied %s' %
              (ok0, not r1, not r2, planted))
        return 0 if res else 1
    f = argv[1] if len(argv) > 1 else 'Brownfield/GreenCaresA1J.lean'
    hard = open(f, encoding='utf-8').read()
    n = 0
    for pf, pn, hn in PAIRS:
        ok, why = check(open(pf, encoding='utf-8').read(), pn, hard, hn)
        n += ok
        print('  %s %s vs %s: %s' % ('HOLDS' if ok else 'FAILS', hn, pn, why))
    print('check_a1j_twins: %d/%d' % (n, len(PAIRS)))
    return 0 if n == len(PAIRS) else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
