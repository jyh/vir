/-
  [row 743 stage 0b, PREDICTIONS-HARDENED-SJ-0: DERIVED from GreenSumCopyFcv.lean by tools/mk_sumcopy_fcvj.py: asserted renames (namespace SF → SFJ), StepJ imported, ONE `letIteT_rule` step at each of block 4's two poison statements (the fact in both address forms), and greenF's 16 poison-fill stores into buf at entry (SJ-0b); row 813: greenFc's post over the filled frame `neg16 pb g`, the stores rewritten to it by `fill16_eq`]
  STATUS-vir row 594 stage 0b (PREDICTIONS-SUMCOPY-CV): sum_copy's FRAME-CAP term (TL_sum_copy_fcvj, T `--layer --no-default
  --cap-var --frame-cap`), closed by its two caps (`eSf'`: Γ₀ = [CAP_buf, CAP_src], buf the caller's frame pb, src the caller's
  p), is safe and returns the sum of the first min(n, 16) cells, on EVERY frame contents g. The frame's cells end as some bytes.
  A PORT of row 513's proof over the alloc layer term (TLGreen.lean's `loopL`, TLGreen2.lean's `loopL_exit2`, `fromTag3`,
  `greenL`), step for step, with four named differences:
  (1) block 0 has no `alloc`: the frame pb is in the state from the entry;
  (2) block 6 (the dispatcher's default under `--no-default`) has no `free`, so the post keeps the frame (`PostF`), and tag 6
      is reached through six false tests with no seventh;
  (3) each load and store is preceded by T's cap-var `letE (ret cap) …`, one `letRet_rule` step;
  (4) the entry is the closed instance, its equation spliced from tools/splice_entry_cv.py's output.
  The heartbeat and recursion options are the source's own, per declaration.
  Row 813 (PRICE-SUMCOPY-OUT): the frame's contents are EXPLICIT. `cpyF f p pb i g` (the first i cells of src copied into the
  frame, the rest g's) is the loop's invariant and `PostFx … G` the post with the frame holding G; `greenFc` states the frame
  at min(n, 16), and `greenF` (the frame holding some bytes) is its corollary, its statement unchanged.
-/
import Brownfield.TLGreen2
import Brownfield.SumCopyFcvjProbe
import Brownfield.S2B.StepJ

namespace Brownfield.SFJ
open VIRC VIRL1 VIRL2
open Brownfield.SJ (letIteT_rule)

def DlF : Tm₂ := raiseT tl_sum_copy_fcvj_body
def FatF : Atom₂ := .fix tunit tunit DlF

theorem FatF_subst (k : Nat) (v : Atom₂) : FatF.subst k v = FatF := Atom.subst_wfB FatF (n := 0) v rfl (Nat.zero_le k)

theorem app_fix_ruleF {P : Assn} {a v : Atom₂} {Q : Atom₂ → Assn} (hv : Atom.eval a = some v)
    (h : Triple P ((DlF.subst 0 v).subst 0 FatF) Q) : Triple P (.app FatF a) Q :=
  pure_step_rule (.appFix (τ₁ := tunit) (τ₂ := tunit) (e := DlF) rfl hv)
    (det_app (.appFix (τ₁ := tunit) (τ₂ := tunit) (e := DlF) rfl hv)) h

/-- The initial state after the ofInt entry: tag 0, n, three zeros, src, the frame, and the tail. -/
def st0F (n p pb : Int) : Atom₂ :=
  .pair (.const (.int 0)) (.pair (b32 n) (.pair (b32 0) (.pair (b32 0) (.pair (b32 0)
    (.pair (.const (.cap p)) (.pair (.const (.cap pb)) (.const (.int 0))))))))

/-- F3 (bf-309): the dispatcher's state atoms are closed (constants only), so a substitution leaves them alone. Without
  these, `simp only [Atom.subst]` cannot see through the folded `stL`/`st0F`, every step wraps the state in one more
  `Atom.subst` (17 in block 4), and the jump's `rfl` timed out at 8M, with v explicit or inferred. -/
theorem stL_subst (k n0 m s i p pb : Int) (j : Nat) (v : Atom₂) : (stL k n0 m s i p pb).subst j v = stL k n0 m s i p pb :=
  Atom.subst_wfB (stL k n0 m s i p pb) (n := 0) v rfl (Nat.zero_le j)

theorem st0F_subst (n p pb : Int) (j : Nat) (v : Atom₂) : (st0F n p pb).subst j v = st0F n p pb :=
  Atom.subst_wfB (st0F n p pb) (n := 0) v rfl (Nat.zero_le j)

/-- The post: the answer as a `bits 32`, src unchanged, and the frame holding some bytes. -/
def PostF (p pb : Int) (L : Nat) (f : Int → Int) (m : Int) : Atom₂ → Assn :=
  fun v σ => v = b32 (sumTo f p m) ∧ (RegionAt p L f ∗ (fun σ' => ∃ g, RegionAt pb 16 g σ')) σ

theorem post_exF {p pb : Int} {L : Nat} {f g : Int → Int} {σ : Store} (h : (RegionAt p L f ∗ RegionAt pb 16 g) σ) :
    (RegionAt p L f ∗ (fun σ' => ∃ g, RegionAt pb 16 g σ')) σ := by
  obtain ⟨σ₁, σ₂, hd, he, h1, h2⟩ := h
  exact ⟨σ₁, σ₂, hd, he, h1, g, h2⟩

/-- sum_copy's frame after its first i trips: cells pb … pb+i−1 hold src's cells p … p+i−1; every other cell is g's. -/
def cpyF (f : Int → Int) (p pb i : Int) (g : Int → Int) : Int → Int :=
  fun a => if pb ≤ a ∧ a < pb + i then f (p + (a - pb)) else g a

/-- The loop's store at cell i extends the copied prefix by one. -/
theorem cpyF_succ (f : Int → Int) (p pb i : Int) (g : Int → Int) (hi : 0 ≤ i) :
    Function.update (cpyF f p pb i g) (pb + (0 + i)) (f (p + (0 + i))) = cpyF f p pb (i + 1) g := by
  funext a
  simp only [Function.update_apply, cpyF]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- No cell is copied before the first trip (and none when the count is not positive). -/
theorem cpyF_nonpos (f : Int → Int) (p pb i : Int) (g : Int → Int) (hi : i ≤ 0) : cpyF f p pb i g = g := by
  funext a
  simp only [cpyF]
  split_ifs <;> first | rfl | omega

/-- The post with the frame's contents EXPLICIT: the answer, src unchanged, and the frame holding G. -/
def PostFx (p pb : Int) (L : Nat) (f : Int → Int) (m : Int) (G : Int → Int) : Atom₂ → Assn :=
  fun v σ => v = b32 (sumTo f p m) ∧ (RegionAt p L f ∗ RegionAt pb 16 G) σ

/-- Row 813: the frame after T's `--poison-join` fill (row 743 SJ-0b): every one of its 16 cells −1, every other cell g's. -/
def neg16 (pb : Int) (g : Int → Int) : Int → Int :=
  fun a => if pb ≤ a ∧ a < pb + 16 then -1 else g a

/-- Row 813: the first k of T's fill stores over g (offsets 0 … k−1, value −1), one `Function.update` per store. -/
def fillTo (pb : Int) (g : Int → Int) : Nat → Int → Int
  | 0 => g
  | k + 1 => Function.update (fillTo pb g k) (pb + k) (-1)

theorem fillTo_eq (pb : Int) (g : Int → Int) (k : Nat) :
    fillTo pb g k = fun a => if pb ≤ a ∧ a < pb + k then -1 else g a := by
  induction k with
  | zero => funext a; simp only [fillTo]; split_ifs <;> first | rfl | omega
  | succ k ih => funext a; simp only [fillTo, ih, Function.update_apply]; split_ifs <;> first | rfl | omega

/-- Row 813: greenFc's 16 entry stores (offsets 0..15, value −1), as the one function `neg16` (the chain is `fillTo pb g 16`
  by definition). -/
theorem fill16_eq (pb : Int) (g : Int → Int) :
    Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update g (pb + 0) (-1)) (pb + 1) (-1)) (pb + 2) (-1)) (pb + 3) (-1)) (pb + 4) (-1)) (pb + 5) (-1)) (pb + 6) (-1)) (pb + 7) (-1)) (pb + 8) (-1)) (pb + 9) (-1)) (pb + 10) (-1)) (pb + 11) (-1)) (pb + 12) (-1)) (pb + 13) (-1)) (pb + 14) (-1)) (pb + 15) (-1) = neg16 pb g :=
  fillTo_eq pb g 16

/- The loop's exit for any i ≥ m on the i32 range: tag 3's compare is false, then tag 6 (the default) returns s. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem loopF_exit (p pb n0 m s i : Int) (L : Nat) (f : Int → Int) (g : Int → Int)
    (hm1 : -2147483648 ≤ m) (hm2 : m < 2147483648) (hi1 : -2147483648 ≤ i) (hi2 : i < 2147483648) (hge : ¬ i < m)
    (hsv : s = sumTo f p m) :
    Triple (RegionAt p L f ∗ RegionAt pb 16 g) ((DlF.subst 0 (stL 3 n0 m s i p pb)).subst 0 FatF) (PostFx p pb L f m g) := by
  simp only [DlF, tl_sum_copy_fcvj_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine ite_false_rule rfl (by decide) ?_
  refine ite_false_rule rfl (by decide) ?_
  refine ite_false_rule rfl (by decide) ?_
  refine ite_true_rule rfl (by decide) ?_
  refine mopR (vs := [b32 i, b32 m]) (c := .bool (decide (i < m))) rfl
    (by rw [b32, b32, constsOf_two, Option.bind_some]; exact cmp_slt32 hi1 hi2 hm1 hm2) ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine ite_false_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, hge]) ?_
  refine app_fix_ruleF (v := stL 6 n0 m s i p pb) rfl ?_
  simp only [DlF, tl_sum_copy_fcvj_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine ite_false_rule rfl (by decide) ?_
  refine ite_false_rule rfl (by decide) ?_
  refine ite_false_rule rfl (by decide) ?_
  refine ite_false_rule rfl (by decide) ?_
  refine ite_false_rule rfl (by decide) ?_
  refine ite_false_rule rfl (by decide) ?_
  refine ret_rule' rfl (fun σ hσ => ⟨?_, hσ⟩)
  simp only [b32, hsv]

/-! The loop: T's dispatcher entered at tag 3 with i of m done, by induction on the remaining trip count (TLGreen's `loopL`). -/

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem loopF (p pb n0 m : Int) (L : Nat) (f g0 : Int → Int) (hmL : m ≤ L) (hm0 : 0 ≤ m) (hm16 : m ≤ 16)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 255) :
    ∀ (k : Nat) (i s : Int), k = (m - i).toNat → 0 ≤ i → i ≤ m →
      s = sumTo f p i → 0 ≤ s → s ≤ 255 * i →
      Triple (RegionAt p L f ∗ RegionAt pb 16 (cpyF f p pb i g0)) ((DlF.subst 0 (stL 3 n0 m s i p pb)).subst 0 FatF)
        (PostFx p pb L f m (cpyF f p pb m g0)) := by
  intro k
  induction k with
  | zero =>
    intro i s hk hi0 him hs hs0 hs1
    have him' : i = m := by omega
    subst him'
    exact loopF_exit p pb n0 i s i L f (cpyF f p pb i g0) (by omega) (by omega) (by omega) (by omega) (by omega) hs
  | succ k ih =>
    intro i s hk hi0 him hs hs0 hs1
    have hlt : i < m := by omega
    have hfi := hf (p + (0 + i))
    simp only [DlF, tl_sum_copy_fcvj_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    refine mopR (vs := [b32 i, b32 m]) (c := .bool (decide (i < m))) rfl
      (by rw [b32, b32, constsOf_two, Option.bind_some]; exact cmp_slt32 (by omega) (by omega) (by omega) (by omega)) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
    refine ite_true_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, hlt]) ?_
    refine app_fix_ruleF (v := stL 4 n0 m s i p pb) rfl ?_
    simp only [DlF, tl_sum_copy_fcvj_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    -- for.body: src[i] by sext/toIntS; ofInt 8; buf[i] := toIntU 8 of it; buf[i] read back; zext; s := s + it (chk addNsw).
    -- Each memory op is preceded by T's cap-var `letE (ret cap)`: one letRet_rule step (difference (3)).
    refine mopR (vs := [b32 i]) (c := .bits .w64 (BitVec.ofInt 64 i)) rfl
      (by rw [b32, constsOf_one, Option.bind_some]; exact sext32_64 (by omega) (by omega)) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
    refine mopR (vs := [.const (.bits .w64 (BitVec.ofInt 64 i))]) (c := .int i) rfl
      (by rw [constsOf_one, Option.bind_some]; exact toIntS64 (by omega) (by omega)) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
    refine letRet_rule rfl ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
    refine ldL (j := 0 + i) rfl ⟨by omega, by omega⟩ ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
    -- row 743: T's poison statement after the load: the cell is f (p + (0 + i)), a byte (hfi), so its test takes `ret 0`;
    -- the fact in both address forms (the simp line before it writes `0 + i` as `i`: SJ-0's bf-543 cause 1)
    refine letIteT_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, hfi.1, hfi.2, (hf (p + i)).1, (hf (p + i)).2]) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
    refine mopR (vs := [.const (.int (f (p + (0 + i))))]) (c := .bits .w8 (BitVec.ofInt 8 (f (p + (0 + i))))) rfl
      (by rw [constsOf_one, Option.bind_some]; exact ofIntW .w8 _) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
    refine mopR (vs := [b32 i]) (c := .bits .w64 (BitVec.ofInt 64 i)) rfl
      (by rw [b32, constsOf_one, Option.bind_some]; exact sext32_64 (by omega) (by omega)) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
    refine mopR (vs := [.const (.bits .w64 (BitVec.ofInt 64 i))]) (c := .int i) rfl
      (by rw [constsOf_one, Option.bind_some]; exact toIntS64 (by omega) (by omega)) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
    refine mopR (vs := [.const (.bits .w8 (BitVec.ofInt 8 (f (p + (0 + i)))))]) (c := .int (f (p + (0 + i)))) rfl
      (by rw [constsOf_one, Option.bind_some]; exact toIntU8 hfi.1 hfi.2) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
    refine letRet_rule rfl ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
    refine stR (j := 0 + i) (w := f (p + (0 + i))) rfl ⟨by omega, by omega⟩ ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
    refine mopR (vs := [b32 i]) (c := .bits .w64 (BitVec.ofInt 64 i)) rfl
      (by rw [b32, constsOf_one, Option.bind_some]; exact sext32_64 (by omega) (by omega)) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
    refine mopR (vs := [.const (.bits .w64 (BitVec.ofInt 64 i))]) (c := .int i) rfl
      (by rw [constsOf_one, Option.bind_some]; exact toIntS64 (by omega) (by omega)) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
    refine letRet_rule rfl ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
    refine ldR (j := 0 + i) rfl ⟨by omega, by omega⟩ ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff,
      Function.update_self, FatF_subst, stL_subst, st0F_subst]
    -- row 743: T's poison statement after the load: the cell is f (p + (0 + i)), a byte (hfi), so its test takes `ret 0`;
    -- the fact in both address forms (the simp line before it writes `0 + i` as `i`: SJ-0's bf-543 cause 1)
    refine letIteT_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, hfi.1, hfi.2, (hf (p + i)).1, (hf (p + i)).2]) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
    refine mopR (vs := [.const (.int (f (p + (0 + i))))]) (c := .bits .w8 (BitVec.ofInt 8 (f (p + (0 + i))))) rfl
      (by rw [constsOf_one, Option.bind_some]; exact ofIntW .w8 _) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
    refine mopR (vs := [.const (.bits .w8 (BitVec.ofInt 8 (f (p + (0 + i)))))])
      (c := .bits .w32 (BitVec.ofInt 32 (f (p + (0 + i))))) rfl
      (by rw [constsOf_one, Option.bind_some]; exact zext8_32 hfi.1 hfi.2) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
    refine mopR (vs := [b32 s, .const (.bits .w32 (BitVec.ofInt 32 (f (p + (0 + i)))))])
      (c := .bits .w32 (BitVec.ofInt 32 (s + f (p + (0 + i))))) rfl
      (by rw [b32, constsOf_two, Option.bind_some]
          exact addNsw32 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
    refine app_fix_ruleF (v := stL 5 n0 m (s + f (p + (0 + i))) i p pb) rfl ?_
    simp only [DlF, tl_sum_copy_fcvj_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    -- for.inc: i := i + 1 (chk addNsw)
    refine mopR (vs := [b32 i, .const (.bits .w32 (BitVec.ofNat Width.w32.n 1))]) (c := .bits .w32 (BitVec.ofInt 32 (i + 1))) rfl
      (by rw [b32, constsOf_two, Option.bind_some]
          exact addNsw32 (b := 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
    refine app_fix_ruleF (v := stL 3 n0 m (s + f (p + (0 + i))) (i + 1) p pb) rfl ?_
    have hs' : s + f (p + (0 + i)) = sumTo f p (i + 1) := by rw [sumTo_succ f p i hi0, hs, Int.zero_add]
    rw [cpyF_succ f p pb i g0 hi0]
    exact ih (i + 1) (s + f (p + (0 + i))) (by omega) (by omega) (by omega) hs' (by omega) (by omega)

/-- From tag 3 with nothing summed yet: `loopF` when 0 ≤ m, the exit when m < 0 (TLGreen2's `fromTag3`). -/
theorem fromTag3F (p pb n0 m : Int) (L : Nat) (f : Int → Int) (g : Int → Int) (hm1 : -2147483648 ≤ m) (hm16 : m ≤ 16)
    (hmL : m ≤ L) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 255) :
    Triple (RegionAt p L f ∗ RegionAt pb 16 g) ((DlF.subst 0 (stL 3 n0 m 0 0 p pb)).subst 0 FatF)
      (PostFx p pb L f m (cpyF f p pb m g)) := by
  by_cases hm0 : 0 ≤ m
  · have h := loopF p pb n0 m L f g hmL hm0 hm16 hf _ 0 0 rfl le_rfl hm0 (sumTo_zero f p).symm le_rfl (by omega)
    rwa [cpyF_nonpos f p pb 0 g le_rfl] at h
  · have hz : sumTo f p m = 0 := by
      have : m.toNat = 0 := by omega
      simp [sumTo, this, sumN]
    rw [cpyF_nonpos f p pb m g (by omega)]
    exact loopF_exit p pb n0 m 0 0 L f g hm1 (by omega) (by omega) (by omega) (by omega) hz.symm

/-- The CLOSED instance of sum_copy's frame-cap term: Γ₀ = [CAP_buf, CAP_src] (index 0 first), each substituted in turn
  (CAP_buf by the frame pb, CAP_src by p). -/
def eSf' (pb p n : Int) : Tm₂ := ((eSf n).subst 0 (.const (.cap pb) : Atom₂)).subst 0 (.const (.cap p) : Atom₂)

set_option maxRecDepth 200000 in
/-- The closed instance folds to the entry with the dispatcher's fix atom as `FatF` and the caps in the state's two cap slots
  (the right-hand side is tools/splice_entry_cv.py's output, spliced by a replace script, never typed; difference (4)). -/
theorem eSf'_eq (pb p n : Int) : eSf' pb p n =
    .letOp (.m (.ofInt .w32)) [(.const (.int n))] tunit (.app FatF (.pair (.const (.int 0)) (.pair (.var 0) (.pair (.const (.bits .w32 (BitVec.ofNat Width.w32.n 0))) (.pair (.const (.bits .w32 (BitVec.ofNat Width.w32.n 0))) (.pair (.const (.bits .w32 (BitVec.ofNat Width.w32.n 0))) (.pair (.const (.cap p)) (.pair (.const (.cap pb)) (.const (.int 0)))))))))) := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- **sum_copy over its frame, its contents explicit (row 813):** for every frame contents g, the closed frame-cap term is safe,
  returns the sum of the first min(n, 16) cells of src as a `bits 32`, leaves src unchanged, and leaves the frame holding
  `cpyF f p pb (min n 16) (neg16 pb g)`: its first min(n, 16) cells copied from src, the rest −1 (T's fill at entry). TLGreen2's `greenL`, with
  differences (1)–(4). -/
theorem greenFc (p pb n : Int) (L : Nat) (f g : Int → Int) (hn1 : -2147483648 ≤ n) (hn2 : n < 2147483648)
    (hL : min n 16 ≤ L) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 255) :
    Triple (RegionAt p L f ∗ RegionAt pb 16 g) (eSf' pb p n) (PostFx p pb L f (min n 16) (cpyF f p pb (min n 16) (neg16 pb g))) := by
  rw [eSf'_eq]
  refine mopR (vs := [.const (.int n)]) (c := .bits .w32 (BitVec.ofInt 32 n)) rfl
    (by rw [constsOf_one, Option.bind_some]; exact ofIntW .w32 n) ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, FatF_subst, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
    Nat.reduceEqDiff, stL_subst, st0F_subst]
  refine app_fix_ruleF (v := st0F n p pb) rfl ?_
  simp only [DlF, tl_sum_copy_fcvj_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine ite_true_rule rfl (by decide) ?_
  -- row 743 (SJ-0b): T's `--poison-join` fills the frame array buf with −1 (an unwritten i8 cell faults): 16 stores, offsets
  -- 0..15, each after its cap-var `letE (ret cap)`; buf's contents are existential in PostF and generic in loopF
  refine letRet_rule rfl ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine stR (j := 0) (w := -1) rfl ⟨by omega, by omega⟩ ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine letRet_rule rfl ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine stR (j := 1) (w := -1) rfl ⟨by omega, by omega⟩ ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine letRet_rule rfl ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine stR (j := 2) (w := -1) rfl ⟨by omega, by omega⟩ ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine letRet_rule rfl ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine stR (j := 3) (w := -1) rfl ⟨by omega, by omega⟩ ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine letRet_rule rfl ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine stR (j := 4) (w := -1) rfl ⟨by omega, by omega⟩ ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine letRet_rule rfl ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine stR (j := 5) (w := -1) rfl ⟨by omega, by omega⟩ ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine letRet_rule rfl ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine stR (j := 6) (w := -1) rfl ⟨by omega, by omega⟩ ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine letRet_rule rfl ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine stR (j := 7) (w := -1) rfl ⟨by omega, by omega⟩ ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine letRet_rule rfl ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine stR (j := 8) (w := -1) rfl ⟨by omega, by omega⟩ ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine letRet_rule rfl ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine stR (j := 9) (w := -1) rfl ⟨by omega, by omega⟩ ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine letRet_rule rfl ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine stR (j := 10) (w := -1) rfl ⟨by omega, by omega⟩ ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine letRet_rule rfl ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine stR (j := 11) (w := -1) rfl ⟨by omega, by omega⟩ ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine letRet_rule rfl ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine stR (j := 12) (w := -1) rfl ⟨by omega, by omega⟩ ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine letRet_rule rfl ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine stR (j := 13) (w := -1) rfl ⟨by omega, by omega⟩ ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine letRet_rule rfl ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine stR (j := 14) (w := -1) rfl ⟨by omega, by omega⟩ ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine letRet_rule rfl ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  refine stR (j := 15) (w := -1) rfl ⟨by omega, by omega⟩ ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  -- row 813: the 16 stores' frame as one function
  rw [fill16_eq pb g]
  -- entry: c := 16 < n; if c then tag 1 (m := 16) else tag 2 (m := n). No alloc: the frame pb is already in the state.
  refine mopR (vs := [b32 16, b32 n]) (c := .bool (decide (16 < n))) rfl
    (by rw [b32, b32, constsOf_two, Option.bind_some]; exact cmp_slt32 (by omega) (by omega) hn1 hn2) ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
  by_cases hn : 16 < n
  · refine ite_true_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, hn]) ?_
    refine app_fix_ruleF (v := stL 1 n n 0 0 p pb) rfl ?_
    simp only [DlF, tl_sum_copy_fcvj_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    refine app_fix_ruleF (v := stL 2 n 16 0 0 p pb) rfl ?_
    simp only [DlF, tl_sum_copy_fcvj_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    refine app_fix_ruleF (v := stL 3 n 16 0 0 p pb) rfl ?_
    have hm : min n 16 = 16 := by omega
    rw [hm]
    exact fromTag3F p pb n 16 L f _ (by omega) le_rfl (by omega) hf
  · refine ite_false_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, hn]) ?_
    refine app_fix_ruleF (v := stL 2 n n 0 0 p pb) rfl ?_
    simp only [DlF, tl_sum_copy_fcvj_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, FatF_subst, stL_subst, st0F_subst]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    refine app_fix_ruleF (v := stL 3 n n 0 0 p pb) rfl ?_
    have hm : min n 16 = n := by omega
    rw [hm]
    exact fromTag3F p pb n n L f _ hn1 (by omega) (by omega) hf

/-- **sum_copy over its frame (BF5 with the frame a caller region):** for every frame contents g, the closed frame-cap term is
  safe, returns the sum of the first min(n, 16) cells of src as a `bits 32`, leaves src unchanged and the frame holding some
  bytes. Since row 813 a corollary of `greenFc` (the frame's contents forgotten); the statement is unchanged. -/
theorem greenF (p pb n : Int) (L : Nat) (f g : Int → Int) (hn1 : -2147483648 ≤ n) (hn2 : n < 2147483648)
    (hL : min n 16 ≤ L) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 255) :
    Triple (RegionAt p L f ∗ RegionAt pb 16 g) (eSf' pb p n) (PostF p pb L f (min n 16)) :=
  conseq (fun _ h => h) (fun _ _ h => ⟨h.1, post_exF h.2⟩) (greenFc p pb n L f g hn1 hn2 hL hf)

end Brownfield.SFJ

#print axioms Brownfield.SFJ.eSf'_eq
#print axioms Brownfield.SFJ.cpyF_succ
#print axioms Brownfield.SFJ.cpyF_nonpos
#print axioms Brownfield.SFJ.fillTo_eq
#print axioms Brownfield.SFJ.fill16_eq
#print axioms Brownfield.SFJ.loopF_exit
#print axioms Brownfield.SFJ.loopF
#print axioms Brownfield.SFJ.fromTag3F
#print axioms Brownfield.SFJ.greenFc
#print axioms Brownfield.SFJ.greenF
