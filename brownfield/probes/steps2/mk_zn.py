#!/usr/bin/env python3
"""mk_zn.py: writes Brownfield/StepsCheckZN.lean from StepsCheckZK.lean's text (STATUS-vir row 1034, PREDICTIONS-STEPS-Z-PACKED.md, Addendum 2). Each
replacement names how often its text must occur. The texts of chkLetZ, chkZ, chkLetZ_sound and chkZ_sound are compared before and after: they must not change.
mk_zn.py --red N: attempts/StepsCheckZNRedN.lean, the same with one rule too weak, and the one declaration that must fail in it:
  1  dropOk asks nothing of the callee's x                               dropOk_sound
  2  Z-TEST learns any cell that was tested, not only the first unknown  refineZ_sound
  3  Z-KNOWN raises Z's low end to nz + the box's HIGH x                 zkB_sound"""
import os, re, sys
B = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'Brownfield')
s = src = open(f'{B}/StepsCheckZK.lean', encoding='utf-8').read()


def rep(a, b, n=1):
    global s
    assert s.count(a) == n, (s.count(a), a[:90])
    s = s.replace(a, b)


def cut(a, b, new):
    """The text from the one a up to the next b."""
    global s
    assert s.count(a) == 1, (s.count(a), a[:90])
    i = s.index(a)
    s = s[:i] + new + s[s.index(b, i):]


def decl(t, name):
    m = re.search(rf'^(?:/--(?:(?!-/).)*-/\n)?(?:theorem|def) {name}\b.*?(?=^(?:/--|theorem|def|structure|end|/-!|section|variable)\b|^/-|^end|\Z)', t, re.S | re.M)
    return m[0]


cut('/-\n', 'import Brownfield.StepsCheck2\n', '''/-
  STATUS-vir row 1034, part (2) (PREDICTIONS-STEPS-Z-PACKED.md, Addendum 2): StepsCheckZK with a COUNT of NULs in place of one zero cell. WRITTEN BY A
  SCRIPT (probes/steps2/mk_zn.py) from StepsCheckZK.lean's text; its checker and the two soundness proofs of the runs are unchanged. Not edited by hand.
-/
''')
rep('import Brownfield.StepsCheckL\n', 'import Brownfield.StepsCheckL\nimport Brownfield.ZeroCount\n')
rep('namespace Brownfield.NSZK\n', 'namespace Brownfield.NSZN\n')
rep('end Brownfield.NSZK', 'end Brownfield.NSZN')
rep('''    and the measure Z. -/
structure LP where''', '''    the measure Z; and a ghost: f k says whether the cell at the index + k is a NUL (fixed at a label's entry; a store does not change it). -/
structure LP where''')
rep('  dl : W\n  Z : Nat\n', '  dl : W\n  Z : Nat\n  f : Nat → Bool\n')
cut("/-- The zero cell's index. -/", '/-- StepsCheckL\'s words, and:', '''/-- The words that ZeroCount speaks of. -/
def LP.k (p : LP) : NSZK.LP := ⟨p.x, p.i, p.l, p.b, p.db, p.dl, p.Z⟩

/-- ZP: the Z cells from the index are in the src capability, at least x of them are NULs, f says which, and no dst cell is one of the Z. -/
def ZP (m : WMem) (p : LP) : Prop := ZN m p.k 0 ∧ ZF m p.k p.f

/-- StepsCheck2's box, and nz: the first nz cells from the index are known not to be NULs. -/
structure Box where
  xl : Nat
  xh : Nat
  yl : Nat
  yh : Nat
  nz : Nat

def Box.set (B : Box) : Bool → Nat → Nat → Box
  | true, l, h => ⟨B.xl, B.xh, l, h, B.nz⟩
  | false, l, h => ⟨l, h, B.yl, B.yh, B.nz⟩

def Box.empty (B : Box) : Bool := decide (B.xh < B.xl) || decide (B.yh < B.yl)

/-- A linear claim's least value on the box. -/
def low (a rx ry : Nat) (B : Box) : Nat := a + rx * B.xl + ry * B.yl

/-- (x, Z) is in the box, and the first nz cells are among the Z and are not NULs. -/
abbrev InZ (B : Box) (p : LP) : Prop :=
  B.xl ≤ p.x.toNat ∧ p.x.toNat ≤ B.xh ∧ B.yl ≤ p.Z ∧ p.Z ≤ B.yh ∧ ∀ k, k < B.nz → k < p.Z ∧ p.f k = false

/-- ZP and the box's known cells are ZeroCount's assumption. -/
theorem ZP.nz {m : WMem} {p : LP} {B : Box} (h : ZP m p) (hB : InZ B p) : ZN m p.k B.nz := by
  obtain ⟨⟨a0, a1, a2, -, a4⟩, hf⟩ := h
  exact ⟨a0, a1, a2, fun k hk => ⟨(hB.2.2.2.2 k hk).1, (hf k (hB.2.2.2.2 k hk).1).trans (hB.2.2.2.2 k hk).2⟩, a4⟩

''')
rep('''`cz c`: a src cell loaded at
    the index plus c, whose low byte is 0 if Z ≤ c + 1 (Z-LOAD). `zw c`: a word that is 0 if Z ≤ c + 1. `zt n c`: a truth
    value that is `!n` if Z ≤ c + 1 (row 1024, PRICE-STEPS-Z-K item 2: the offset c; at c = 0 the old forms). -/''',
    '''`cz c`: the src cell at
    the index plus c (Z-LOAD): where c < Z, its low byte is 0 iff f c. `zw c`: a word whose low byte is not 0 unless it is 0, and where c < Z it is
    0 iff f c. `zt n c`: where c < Z, the truth value of n xor f c. -/''')
rep('  | .cz c, w => p.Z ≤ c + 1 → Z8 w\n  | .zw c, w => p.Z ≤ c + 1 → w = 0\n  | .zt n c, w => p.Z ≤ c + 1 → w = boolW (!n)\n',
    '''  | .cz c, w => c < p.Z → (Z8 w ↔ p.f c = true)
  | .zw c, w => (BitVec.setWidth 8 w = 0 → w = 0) ∧ (c < p.Z → (w = 0 ↔ p.f c = true))
  | .zt n c, w => c < p.Z → w = boolW (n ^^ p.f c)
''')
rep('  | .zt n c => if ztest && (t == n) then B.set true (max B.yl (c + 2)) B.yh else B\n',
    '  | .zt n c => if ztest && (t == n) && (c == B.nz) && decide (c + 1 ≤ B.yl) then ⟨B.xl, B.xh, B.yl, B.yh, c + 1⟩ else B\n')
rep('Z-TEST (if `ztest`): where a `zt n c` test came out as n, Z ≤ c + 1 is false, so Z ≥ c + 2. -/',
    'Z-TEST (if `ztest`): where a `zt n c` test came out as n, the cell c is not a NUL; if it is\n    the first that was not known, and one of the Z, one more is known. -/')
rep('/-- Z-KNOWN (if `zknown`): where x ≤ zx on the whole box, ZP holds, so Z ≥ 1. -/',
    '/-- Z-KNOWN (if `zknown`): where x ≤ zx on the whole box, ZP holds, so Z ≥ nz + x. -/')
rep('then B.set true (max B.yl 1) B.yh else B', 'then B.set true (max B.yl (B.nz + B.xl)) B.yh else B')
rep('/-- Z-CALL (i) at the caller\'s corner (X, Z):', '''/-- Z-CALL (i): of the c cells that the callee is further, the known ones cost no string, each of the others one. -/
def dropOk (v : AVZ) (B : Box) (c : Nat) : Bool :=
  match v with
  | .lin d => decide (c - B.nz ≤ (0 - d).toNat)
  | .con w => decide (w.toNat + (c - B.nz) ≤ B.xl)
  | _ => false

/-- Z-CALL (i) at the caller\'s corner (X, Z):''')
rep('decide (0 ≤ c) && decide (c.toNat + 1 ≤ max 1 B.yl) &&',
    'decide (0 ≤ c) && (decide (c.toNat ≤ B.yl) && dropOk (avZ ws e.px) B c.toNat && decide (e.B.nz ≤ B.nz - c.toNat)) &&')
rep('neverZ (avZ ws e.px) B e.zx && decide (e.B.yl ≤ e.B.yh) &&', 'neverZ (avZ ws e.px) B e.zx && decide (e.B.yl ≤ e.B.yh ∧ e.B.nz ≤ e.B.yl) &&')
# the lemmas of the rules
rep('''    have h' : p.Z ≤ c + 1 → w = boolW (!n) := h
    show p.Z ≤ c + 1 → 1 - w = boolW (!!n)
    intro hz
    rw [h' hz]
    cases n <;> rfl''', '''    have h' : c < p.Z → w = boolW (n ^^ p.f c) := h
    show c < p.Z → 1 - w = boolW (!n ^^ p.f c)
    intro hz
    rw [h' hz]
    cases n <;> cases p.f c <;> rfl''')
cut("        have h1' : p.Z ≤ _ + 1 → Z8 y := h1\n", '  · -- Z-TEST, 2:', '''        have h1' : _ < p.Z → (Z8 y ↔ p.f _ = true) := h1
        simp only [VIRL2.MOp.args, decWL, decW, Option.bind_some, Option.map_some, Option.some.injEq] at hd
        subst hd
        obtain rfl := Option.some.inj hr
        exact ⟨zw_of8 _, fun hz => (w8_zero _).trans (h1' hz)⟩
''')
cut("    have h1' : p.Z ≤ _ + 1 → y = 0 := h1\n    obtain rfl", '  · -- Z-TEST, 3:', '''    have h1' : (BitVec.setWidth 8 y = 0 → y = 0) ∧ (_ < p.Z → (y = 0 ↔ p.f _ = true)) := h1
    obtain rfl := Option.some.inj ((apply_sext .p8_32 _).symm.trans hr)
    exact ⟨sx_of8 _, fun hz => ((sx_zero _).trans ⟨h1'.1, fun h => by rw [h]; rfl⟩).trans (h1'.2 hz)⟩
''')
cut("      have h1' : p.Z ≤ _ + 1 → y = 0 := h1\n      have hz0", '    next => trivial', '''      have h1' : (BitVec.setWidth 8 y = 0 → y = 0) ∧ (_ < p.Z → (y = 0 ↔ p.f _ = true)) := h1
      have hz0 : z = 0 := (show z = _ from h2).trans hc
      subst hz0
      obtain rfl := Option.some.inj ((apply_cmp .eq _ _ _).symm.trans hr)
      show _ < p.Z → boolW (VIRL2.Cmp.ap .eq _ _) = boolW (false ^^ p.f _)
      intro hz
      rw [eq_width h1'.1, Bool.false_xor]
      congr 1
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact h1'.2 hz
''')
rep('/-- **mopZ_sound.** An operation\'s answer is as the abstract one says. -/', '''theorem w8_zero (b : BitVec 8) : BitVec.setWidth 64 b = 0 ↔ b = 0 := by
  constructor
  · intro h
    have := congrArg (BitVec.setWidth 8) h
    simpa using this
  · rintro rfl; rfl

theorem zw_of8 (b : BitVec 8) : BitVec.setWidth 8 (BitVec.setWidth 64 b) = 0 → BitVec.setWidth 64 b = 0 := by
  intro h
  rw [w8_zero]
  simpa using h

theorem sx_zero (b : BitVec 8) : BitVec.setWidth 64 (BitVec.signExtend 32 b) = 0 ↔ b = 0 := by
  revert b; decide +kernel

theorem sx_of8 (b : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.signExtend 32 b)) = 0 → BitVec.setWidth 64 (BitVec.signExtend 32 b) = 0 := by
  revert b; decide +kernel

/-- An equality with 0 at a width: a word whose low byte is not 0 unless it is 0 is 0 at every width iff it is 0. -/
theorem eq_width {w : VIRL2.Width} {y : W} (h : BitVec.setWidth 8 y = 0 → y = 0) :
    VIRL2.Cmp.ap .eq (BitVec.setWidth w.n y) (BitVec.setWidth w.n (0 : W)) = decide (y = 0) := by
  show decide (_ = _) = _
  rw [decide_eq_decide]
  constructor
  · intro h1
    apply h
    have h2 := congrArg (BitVec.setWidth 8) h1
    have h8 : 8 ≤ w.n := by cases w <;> decide
    rw [BitVec.setWidth_setWidth_of_le _ h8, BitVec.setWidth_setWidth_of_le _ h8] at h2
    exact h2
  · rintro rfl; rfl

/-- **mopZ_sound.** An operation's answer is as the abstract one says. -/''')
rep('''InZ (B.set true l h) p :=
  ⟨hB.1, hB.2.1, h1, h2⟩''', '''InZ (B.set true l h) p :=
  ⟨hB.1, hB.2.1, h1, h2, hB.2.2.2.2⟩''')
rep('  obtain ⟨h1, h2, h3, h4⟩ := h\n  have a1 : ¬ B.xh < B.xl', '  obtain ⟨h1, h2, h3, h4, -⟩ := h\n  have a1 : ¬ B.xh < B.xl')
cut('    have h1 : p.Z ≤ c + 1 → boolW t = boolW (!n) := h\n', '  | _ => exact hB\n\ntheorem ZP.one', '''    have h1 : c < p.Z → boolW t = boolW (n ^^ p.f c) := h
    simp only [refineZ]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨-, htn⟩, hcn⟩, hcy⟩ := hc
      have hcZ : c < p.Z := by have := hB.2.2.1; omega
      have hf : p.f c = false := by
        have h3 := boolW_inj (h1 hcZ)
        rw [htn] at h3
        revert h3
        cases n <;> cases p.f c <;> simp
      refine ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, fun k hk => ?_⟩
      rcases Nat.lt_or_ge k B.nz with hk1 | hk1
      · exact hB.2.2.2.2 k hk1
      · obtain rfl : k = c := by have : k < c + 1 := hk; omega
        exact ⟨hcZ, hf⟩
    · exact hB
''')
cut('theorem ZP.one', '/-- Z-KNOWN is right:', '')
rep('/-- Z-KNOWN is right: where x ≤ zx on the whole box, ZP gives Z ≥ 1. -/', '/-- Z-KNOWN is right: where x ≤ zx on the whole box, ZP gives Z ≥ nz + x. -/')
rep('''    have g3 := hB.2.2.1
    have h1 := ZP.one (hZ (by omega))
    exact hB.setz (by omega) hB.2.2.2
''', '''    have g3 := hB.2.2.1
    have h1 : B.nz + p.x.toNat ≤ p.Z := ((hZ (by omega)).nz hB).le
    have g1 := hB.1
    exact hB.setz (by omega) hB.2.2.2.1
''')
cut('/-- Z-LOAD is right:', 'theorem ldZ_sound', '/-- Z-LOAD is right: the loaded word, at the src base and the index plus c, is the cell c. -/\n')
cut('      unfold ZP at hzp\n      obtain ⟨hz1', '    · trivial\n  · trivial\n\n/-- Z-STORE', '''      show c.toNat < p.Z → (Z8 (m (cellAddr p.b iw)) ↔ p.f c.toNat = true)
      intro hz2
      have hct : ((c.toNat : Nat) : Int) = c := Int.toNat_of_nonneg hc0
      have hcell : BitVec.ofInt 64 (p.i.toInt + ((c.toNat : Nat) : Int)) = iw := by
        rw [hct, ← hi', BitVec.ofInt_toInt]
      have h8 : nul m p.k c.toNat = p.f c.toNat := hzp.2 c.toNat hz2
      rw [← h8]
      unfold nul Z8
      rw [decide_eq_true_eq]
      show _ ↔ BitVec.ofInt 8 (m (cellAddr p.b (BitVec.ofInt 64 (p.i.toInt + ((c.toNat : Nat) : Int))))).toInt = 0
      rw [hcell]
''')
cut('/-- Z-STORE is right:', '/-! ## Calls: the four corners decide -/', '''/-- Z-STORE is right: a store into the dst capability leaves ZP. -/
theorem ZP_store {m : WMem} {p : LP} {j x : W} (h : ZP m p) (h1 : 0 ≤ j.toInt) (h2 : j.toInt < p.dl.toInt) :
    ZP (Function.update m (cellAddr p.db j) x) p :=
  ⟨ZN.store (p := p.k) h.1 h1 h2, ZF.store (p := p.k) h.2 h.1 h1 h2⟩

/-- The callee's assumption, c cells further, when its dst words are the caller's, or it has none (its dst length 0). -/
theorem ZP_call {m : WMem} {p q : LP} {B : Box} {c : Nat} (h : ZP m p) (hB : InZ B p) (hb : q.b = p.b) (hl : q.l = p.l)
    (hd : q.dl = 0 ∨ (q.db = p.db ∧ q.dl = p.dl)) (hi : q.i.toInt = p.i.toInt + (c : Int)) (hZ : q.Z + c = p.Z)
    (hx : q.x.toNat + (c - B.nz) ≤ p.x.toNat) (hf : ∀ k, q.f k = p.f (k + c)) : ZP m q := by
  have hn := h.nz hB
  constructor
  · rcases hd with h0 | ⟨hdb, hdl⟩
    · have hn' : ZN m (⟨p.x, p.i, p.l, p.b, q.db, q.dl, p.Z⟩ : NSZK.LP) B.nz := by
        obtain ⟨a0, a1, a2, a3, -⟩ := hn
        refine ⟨a0, a1, a2, a3, fun k _ j hj1 hj2 => ?_⟩
        have hj3 : j.toInt < q.dl.toInt := hj2
        rw [h0, show (0 : W).toInt = 0 by decide] at hj3
        omega
      exact (ZN.steps c (q := q.k) hn' hb hl rfl rfl hi hZ hx).weaken (Nat.zero_le _) rfl rfl rfl rfl rfl rfl (Nat.le_refl _)
    · exact (ZN.steps c (q := q.k) hn hb hl hdb hdl hi hZ hx).weaken (Nat.zero_le _) rfl rfl rfl rfl rfl rfl (Nat.le_refl _)
  · intro k hk
    have hk' : k < q.Z := hk
    have h2 : nul m p.k (k + c) = p.f (k + c) := h.2 (k + c) (show k + c < p.Z by omega)
    rw [hf k, ← h2]
    unfold nul
    show decide (BitVec.ofInt 8 (m (cellAddr q.b (BitVec.ofInt 64 (q.i.toInt + (k : Int))))).toInt = 0) =
      decide (BitVec.ofInt 8 (m (cellAddr p.b (BitVec.ofInt 64 (p.i.toInt + ((k + c : Nat) : Int))))).toInt = 0)
    rw [hb, hi, show p.i.toInt + (c : Int) + (k : Int) = p.i.toInt + ((k + c : Nat) : Int) by omega]

/-- Z-CALL (i)'s strings: the callee's x and the cells that were not known fit in the caller's x. -/
theorem dropOk_sound {v : AVZ} {B : Box} {c l h X : Nat} (hx : xOk v B l h = true) (hd : dropOk v B c = true) (hX : B.xl ≤ X) :
    xval v X + (c - B.nz) ≤ X := by
  cases v <;> simp only [xOk, dropOk, xval, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at hx hd ⊢ <;> omega

''')
rep('0 ≤ c ∧ c.toNat + 1 ≤ max 1 B.yl ∧ avZ ws e.pl = .len', '0 ≤ c ∧ (c.toNat ≤ B.yl ∧ dropOk (avZ ws e.px) B c.toNat = true ∧ e.B.nz ≤ B.nz - c.toNat) ∧ avZ ws e.pl = .len')
rep('''    obtain ⟨g1, g2, g3, g4, g5, g7, g8, g9, g10, g11, g12, g13⟩ := h
    exact ⟨c, hc, g1, g2, AVZ''', '''    obtain ⟨g1, g2a, g2b, g2c, g3, g4, g5, g7, g8, g9, g10, g11, g12, g13⟩ := h
    exact ⟨c, hc, g1, ⟨g2a, g2b, g2c⟩, AVZ''')
rep('neverZ (avZ ws e.px) B e.zx = true ∧ e.B.yl ≤ e.B.yh ∧ fitsN', 'neverZ (avZ ws e.px) B e.zx = true ∧ (e.B.yl ≤ e.B.yh ∧ e.B.nz ≤ e.B.yl) ∧ fitsN')
rep('''  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h
  exact ⟨g1, g2, g3, g4, g5, g6⟩''', '''  obtain ⟨g1, g2, g2', g3, g4, g5, g6⟩ := h
  exact ⟨g1, ⟨g2, g2'⟩, g3, g4, g5, g6⟩''')
# callZ_sound: the callee's words, with its ghost
rep("  have hent : ∀ Z' : Nat, List", "  have hent : ∀ (Z' : Nat) (f' : Nat → Bool), List")
rep("ws[e.pdl]?.getD 0, Z'⟩) (entryZ P k.toNat e) (ws ++ [l]) := fun Z' =>", "ws[e.pdl]?.getD 0, Z', f'⟩) (entryZ P k.toNat e) (ws ++ [l]) := fun Z' f' =>")
rep('  have g4 := hB.2.2.2\n  rcases gm', '  have g4 := hB.2.2.2.1\n  rcases gm')
rep('obtain ⟨c, hc1, hc0, hc2, hpl', 'obtain ⟨c, hc1, hc0, ⟨hc2, hdr, hnz⟩, hpl')
FC = 'p.Z - c.toNat, fun k => p.f (k + c.toNat)⟩'
rep('''        p.Z - c.toNat⟩ :=
      ⟨hx2, hx3, (show e.B.yl ≤ p.Z - c.toNat by omega), (show p.Z - c.toNat ≤ e.B.yh by omega)⟩''', f'''        {FC} :=
      ⟨hx2, hx3, (show e.B.yl ≤ p.Z - c.toNat by omega), (show p.Z - c.toNat ≤ e.B.yh by omega), fun k hk => by
        have := hB.2.2.2.2 (k + c.toNat) (by omega)
        exact ⟨show k < p.Z - c.toNat by omega, this.2⟩⟩''')
cut("        ws[e.pdb]?.getD 0, ws[e.pdl]?.getD 0, p.Z - c.toNat⟩ := fun hx' => by", '    refine ⟨k.toNat, e,', f'''        ws[e.pdb]?.getD 0, ws[e.pdl]?.getD 0, {FC} := fun hx' => by
      have hzp := hZ (regionOk_sound hreg g2 (by omega))
      refine ZP_call (c := c.toNat) hzp hB hb' hl' ?_ (show (ws[e.pi]?.getD 0).toInt = p.i.toInt + ((c.toNat : Nat) : Int) by omega)
        (show p.Z - c.toNat + c.toNat = p.Z by omega) (show x'.toNat + (c.toNat - B.nz) ≤ p.x.toNat by rw [hx4]; exact dropOk_sound gx hdr g1)
        (fun _ => rfl)
      rcases hpd with hnd | ⟨hpdb, hpdl⟩
      · left
        show ws[e.pdl]?.getD 0 = 0
        rw [List.getElem?_eq_none (by have := hws.length_eq; omega)]; rfl
      · right
        have hdb' : ws[e.pdb]?.getD 0 = p.db := by
          have := holds_word hws hpdb (fun h => AVZ.noConfusion h); exact this
        have hdl' : ws[e.pdl]?.getD 0 = p.dl := by
          have := holds_word hws hpdl (fun h => AVZ.noConfusion h); exact this
        exact ⟨hdb', hdl'⟩
''')
rep('''      p.Z - c.toNat⟩, ge, hent _, zkB''', f'''      {FC}, ge, hent _ _, zkB''')
rep('obtain ⟨hnv, hyy, c1', 'obtain ⟨hnv, ⟨hyy, hny⟩, c1')
FN = 'e.B.yl, fun _ => false⟩'
rep('        e.B.yl⟩ := ⟨hx2, hx3, Nat.le_refl _, hyy⟩', f'        {FN} := ⟨hx2, hx3, Nat.le_refl _, hyy, fun k hk => ⟨show k < e.B.yl by omega, rfl⟩⟩')
rep("ws[e.pdl]?.getD 0, e.B.yl⟩ := fun hx' => by", f"ws[e.pdl]?.getD 0, {FN} := fun hx' => by")
rep('      e.B.yl⟩, ge, hent _, zkB', f'      {FN}, ge, hent _ _, zkB')
# the main code
rep('(x : W) (Z : Nat) :\n    List.Forall₂ (AVZ.Holds ⟨x, 0, ρ₀[lj]?.getD 0, ρ₀[lb]?.getD 0, ρ₀[ldb]?.getD 0, ρ₀[ldl]?.getD 0, Z⟩)',
    '(x : W) (Z : Nat) (f : Nat → Bool) :\n    List.Forall₂ (AVZ.Holds ⟨x, 0, ρ₀[lj]?.getD 0, ρ₀[lb]?.getD 0, ρ₀[ldb]?.getD 0, ρ₀[ldl]?.getD 0, Z, f⟩)')
rep('(Z : Nat) (m : WMem)\n    (hB : InZ e.B', '(Z : Nat) (f : Nat → Bool) (m : WMem)\n    (hB : InZ e.B')
rep('ρ₀[ldl]?.getD 0, Z⟩)', 'ρ₀[ldl]?.getD 0, Z, f⟩)', 3)
rep("hn w1' Z\n", "hn w1' Z f\n")
for n in ('chkLetZ', 'chkZ', 'chkLetZ_sound', 'chkZ_sound'):
    assert decl(s, n) == decl(src, n) and len(decl(s, n)) > 900, (n, len(decl(s, n)))
s = re.sub(r'^#print axioms .*\n', '', s, flags=re.M)
s = s.rstrip('\n') + ''.join(f'\n#print axioms Brownfield.NSZN.{n}' for n in ('chkZ_sound', 'callZ_sound', 'cheap_mainZ')) + '\n'
out = f'{B}/StepsCheckZN.lean'
if sys.argv[1:2] == ['--red']:
    n = int(sys.argv[2])
    rep(*[('  | .lin d => decide (c - B.nz ≤ (0 - d).toNat)\n  | .con w => decide (w.toNat + (c - B.nz) ≤ B.xl)\n',
           '  | .lin _ => true\n  | .con _ => true\n'),
          (' && (c == B.nz) && decide (c + 1 ≤ B.yl) then', ' && decide (c + 1 ≤ B.yl) then'),
          ('(max B.yl (B.nz + B.xl))', '(max B.yl (B.nz + B.xh))')][n - 1])
    s = s.replace('Brownfield.NSZN', f'Brownfield.NSZNR{n}')
    s = s.replace(f'namespace Brownfield.NSZNR{n}\n', f'namespace Brownfield.NSZNR{n}\nopen Brownfield.NSZN\n', 1)
    out = f'{B}/../attempts/StepsCheckZNRed{n}.lean'
else:   # row 1038 (the read's F3, F4): sentences only, and not in the three red copies, which stay the texts that their logs name
    rep("its checker and the two soundness proofs of the runs are unchanged. Not edited by hand.",
        "the texts of chkZ, chkLetZ and their soundness proofs are\n  unchanged; refineZ, zkB, modeI and modeII, which they call, are not. Not edited by hand.")
    rep("`ofInt w8` of a cell is 0 if Z ≤ 1, so is its `sext p8_32`,\n    and an equality of such a word with 0, at any width, is true if Z ≤ 1. Everything else is unknown. -/",
        "`ofInt w8` of the cell c is 0 iff that cell is a NUL (where c < Z), so is\n    its `sext p8_32`, and an equality of such a word with 0, at any width, is true iff it is one. Everything else is unknown. -/")
    rep("yields a cell whose low byte is 0 if Z ≤ c + 1. -/", "yields the cell c. -/")
open(out, 'x', encoding='utf-8').write(s)
print('written:', s.count('\n'), 'lines;', len([1 for a, b in zip(src.split('\n'), s.split('\n')) if a == b]), 'lines at the same place unchanged')
