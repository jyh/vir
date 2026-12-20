#!/usr/bin/env python3
"""Row 1024, PRICE-STEPS-Z-K item 3 (a claim with no dst capability), applied to Brownfield/StepsCheckZK.lean IN PLACE by
counted replacements (its control probes/steps2/ZKItem3.lean went red first, at G only: bf-1320). A claim says "no dst" by naming
its dst positions past the words (entryZ then marks no word `dbase` or `dlen`, so every store is refused, as Z-STORE asks). The
rule, in Z-CALL (i): the callee's dst words must be the caller's UNLESS the callee's dst length position is past the call's words;
then the callee's dst length is 0 (the word list's default) and ZP's dst clause holds of no cell (`ZP_of_nodst`). The start needs
nothing new: `mainZ` marks no dst word at a position past main's words, and the top theorem's ZP then has a dst length of 0.
[REFUTED for startZ (PREDICTIONS-STEPS-CARES-Z addendum 1): startZ also asks for dbase and dlen in the CALL's words; mk_zk3.py.]
Usage (from brownfield/): python3 -I -B probes/steps2/mk_zk2.py   (refuses unless every replacement count holds; writes in place)"""
import sys

P = 'Brownfield/StepsCheckZK.lean'
t = open(P, encoding='utf-8').read()


def rep(old, new, n, name):
    global t
    c = t.count(old)
    if c != n:
        sys.exit(f'REFUSED {name}: {old[:70]!r} occurs {c} times, expected {n}')
    t = t.replace(old, new)


rep('/-- Z-CALL (i): the callee\'s index is the caller\'s plus c, its src and dst words are the caller\'s, its Z',
    '/-- Z-CALL (i): the callee\'s index is the caller\'s plus c, its src words are the caller\'s, and its dst words too unless its\n'
    '    dst length position is past the call\'s words (no dst: its dst length is 0; row 1024, PRICE-STEPS-Z-K item 3), its Z',
    1, 'modeI doc')
rep('      (avZ ws e.pdb).isDbase && (avZ ws e.pdl).isDlen && decide (e.B.yl + c.toNat ≤ B.yl) &&',
    '      (decide (ws.length ≤ e.pdl) || ((avZ ws e.pdb).isDbase && (avZ ws e.pdl).isDlen)) && decide (e.B.yl + c.toNat ≤ B.yl) &&',
    1, 'modeI')
rep('      avZ ws e.pdb = .dbase ∧ avZ ws e.pdl = .dlen ∧ e.B.yl + c.toNat ≤ B.yl ∧ B.yh ≤ e.B.yh + c.toNat ∧',
    '      (ws.length ≤ e.pdl ∨ (avZ ws e.pdb = .dbase ∧ avZ ws e.pdl = .dlen)) ∧ e.B.yl + c.toNat ≤ B.yl ∧ B.yh ≤ e.B.yh + c.toNat ∧',
    1, 'modeI_spec statement')
rep('    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h\n'
    '    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ := h\n'
    '    exact ⟨c, hc, g1, g2, AVZ.isLen_eq g3, AVZ.isBase_eq g4, AVZ.isDbase_eq g5, AVZ.isDlen_eq g6, g7, g8, g9, g10, g11,\n'
    '      g12, g13⟩\n',
    '    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc] at h\n'
    '    obtain ⟨g1, g2, g3, g4, g5, g7, g8, g9, g10, g11, g12, g13⟩ := h\n'
    '    exact ⟨c, hc, g1, g2, AVZ.isLen_eq g3, AVZ.isBase_eq g4,\n'
    '      g5.imp_right (fun h => ⟨AVZ.isDbase_eq h.1, AVZ.isDlen_eq h.2⟩), g7, g8, g9, g10, g11, g12, g13⟩\n',
    1, 'modeI_spec proof')
rep('/-! ## Calls: the four corners decide -/',
    '''/-- ZP for a claim with no dst capability (its dst length 0): the dst clause holds of no cell. -/
theorem ZP_of_nodst {m : WMem} {p q : LP} (h : ZP m p) (hb : q.b = p.b) (hl : q.l = p.l) (hdl : q.dl = 0)
    (hz : q.zi = p.zi) (h1 : 1 ≤ q.Z) : ZP m q := by
  unfold ZP at h ⊢
  obtain ⟨-, a2, a3, a4, -⟩ := h
  rw [hz, hb, hl, hdl]
  refine ⟨h1, a2, a3, a4, fun j hj1 hj2 => ?_⟩
  have h0 : (0 : W).toInt = 0 := by decide
  omega

/-! ## Calls: the four corners decide -/''', 1, 'ZP_of_nodst')
rep('  · obtain ⟨c, hc1, hc0, hc2, hpl, hpb, hpdb, hpdl, hy1, hy2, hreg, c1, c2, c3, c4⟩ := modeI_spec gm\n',
    '  · obtain ⟨c, hc1, hc0, hc2, hpl, hpb, hpd, hy1, hy2, hreg, c1, c2, c3, c4⟩ := modeI_spec gm\n', 1, 'callZ_sound obtain')
rep('''    have hdb' : ws[e.pdb]?.getD 0 = p.db := by
      have := holds_word hws hpdb (fun h => AVZ.noConfusion h); exact this
    have hdl' : ws[e.pdl]?.getD 0 = p.dl := by
      have := holds_word hws hpdl (fun h => AVZ.noConfusion h); exact this
    have hB2 : InZ e.B''', '''    have hB2 : InZ e.B''', 1, 'callZ_sound dst haves')
rep('''      refine ZP_of hzp hb' hl' hdb' hdl' ?_ (show 1 ≤ p.Z - c.toNat by omega)
      show (ws[e.pi]?.getD 0).toInt + (((p.Z - c.toNat : Nat) : Int) - 1) = p.i.toInt + ((p.Z : Int) - 1)
      omega
''', '''      have hzi : (ws[e.pi]?.getD 0).toInt + (((p.Z - c.toNat : Nat) : Int) - 1) = p.i.toInt + ((p.Z : Int) - 1) := by
        omega
      rcases hpd with hnd | ⟨hpdb, hpdl⟩
      · have hdl0 : ws[e.pdl]?.getD 0 = 0 := by
          rw [List.getElem?_eq_none (by have := hws.length_eq; omega)]; rfl
        exact ZP_of_nodst hzp hb' hl' hdl0 hzi (show 1 ≤ p.Z - c.toNat by omega)
      · have hdb' : ws[e.pdb]?.getD 0 = p.db := by
          have := holds_word hws hpdb (fun h => AVZ.noConfusion h); exact this
        have hdl' : ws[e.pdl]?.getD 0 = p.dl := by
          have := holds_word hws hpdl (fun h => AVZ.noConfusion h); exact this
        exact ZP_of hzp hb' hl' hdb' hdl' hzi (show 1 ≤ p.Z - c.toNat by omega)
''', 1, 'callZ_sound ZP')
open(P, 'w', encoding='utf-8').write(t)
print(f'wrote {P} in place: {t.count(chr(10))} lines')
