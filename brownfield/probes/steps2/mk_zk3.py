#!/usr/bin/env python3
"""Row 1024, PREDICTIONS-STEPS-CARES-Z addendum 1 (SZ2): a start with no dst capability in Brownfield/StepsCheckZK.lean, IN PLACE
by counted replacements (its control probes/steps2/ZKStart.lean went red first, at kz_start only: bf-1325). startZ asked for
dbase and dlen at the first label's dst positions in the CALL's words; c-ares's count passes no dst, and its claims name dst
positions past the call's words (item 3's form). The rule: both dst positions past the call's words, OR dbase and dlen there.
Past the words, entryZ marks no dst word and the entry's dst premises of `entryZ_holds` are vacuous (no word there). Item 3's
mk_zk2.py said "the start needs nothing new"; it read mainZ, not startZ's test of the call's words. chkZ, labelsZ, refusedZ
and their proofs are not touched.
Usage (from brownfield/): python3 -I -B probes/steps2/mk_zk3.py   (refuses unless every replacement count holds; writes in place)"""
import sys

P = 'Brownfield/StepsCheckZK.lean'
t = open(P, encoding='utf-8').read()


def rep(old, new, n, name):
    global t
    c = t.count(old)
    if c != n:
        sys.exit(f'REFUSED {name}: {old[:70]!r} occurs {c} times, expected {n}')
    t = t.replace(old, new)


rep("    a constant, and its src length, src base, dst base and dst length words are the main code's words lj, lb, ldb, ldl. -/\n"
    'def startZ ',
    "    a constant, and its src length, src base, dst base and dst length words are the main code's words lj, lb, ldb, ldl; or\n"
    "    its dst positions are both past the call's words (no dst; row 1024, PREDICTIONS-STEPS-CARES-Z addendum 1). -/\n"
    'def startZ ',
    1, 'startZ doc')
rep('              (avZ ws e.pdb).isDbase = true ∧ (avZ ws e.pdl).isDlen = true then some (s, k.toNat, w1) else none',
    '              ((ws.length ≤ e.pdb ∧ ws.length ≤ e.pdl) ∨ ((avZ ws e.pdb).isDbase = true ∧ (avZ ws e.pdl).isDlen = true)) then\n'
    '            some (s, k.toNat, w1) else none',
    1, 'startZ')
rep('            obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ := hcond\n',
    '            obtain ⟨hc1, hc2, hc3, hc4, hc5, hc67⟩ := hcond\n',
    1, 'cheap_mainZ obtain')
rep('                  (fun w hw => by have := holds_avZ hws e.pdb hw; rw [AVZ.isDbase_eq hc6] at this; exact this)\n'
    '                  (fun w hw => by have := holds_avZ hws e.pdl hw; rw [AVZ.isDlen_eq hc7] at this; exact this) hidx)\n',
    '                  (fun w hw => by\n'
    '                    rcases hc67 with ⟨hn6, -⟩ | ⟨hc6, -⟩\n'
    '                    · rw [List.getElem?_eq_none (by have := hws.length_eq; omega)] at hw; cases hw\n'
    '                    · have := holds_avZ hws e.pdb hw; rw [AVZ.isDbase_eq hc6] at this; exact this)\n'
    '                  (fun w hw => by\n'
    '                    rcases hc67 with ⟨-, hn7⟩ | ⟨-, hc7⟩\n'
    '                    · rw [List.getElem?_eq_none (by have := hws.length_eq; omega)] at hw; cases hw\n'
    '                    · have := holds_avZ hws e.pdl hw; rw [AVZ.isDlen_eq hc7] at this; exact this) hidx)\n',
    1, 'cheap_mainZ dst premises')
rep('  STATUS-vir row 1024 (PRICE-STEPS-Z-K, route step 1, a BASELINE: no Z rule changes)',
    '  STATUS-vir row 1024 (PRICE-STEPS-Z-K, route step 1, a BASELINE: no Z rule changes; items 2 and 3 by mk_zk1.py and mk_zk2.py;\n'
    '  the start with no dst by mk_zk3.py, PREDICTIONS-STEPS-CARES-Z addendum 1)',
    1, 'header')
open(P, 'w', encoding='utf-8').write(t)
print('mk_zk3: 5 replacements, each counted; wrote', P)
