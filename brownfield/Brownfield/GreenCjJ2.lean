/-
  row 1048 S2 (PREDICTIONS-CJSON-S2; DESIGN-CJSON-L2): the three inner loops of cJSON_Minify v1.7.10 over T's hardened term, in STEP lemmas and with no induction. `mini` reads one byte for each
  step and the term passes one loop header for each step, so for each mode and each way the text can begin there is one lemma: from the header's statement at the shorter text, the header's statement here.
  The induction over the text, for all modes at once, is S4's.
  - Part 1: the read-back of the tests (`== 10`, 34, 42, 47, 92) and the way back from the inner loops to b3 (blocks 40 to 46).
  - Part 2: the block paths, over any cells g and any indices.
  - Part 3: the nine lemmas on lists, in GreenCjJ's `At`.
  DECLARED (--void-ret): the term returns 0 where the C returns nothing.
-/
import Brownfield.GreenCjJ

namespace Brownfield.CJV
open VIRC VIRL1 VIRL2
open Brownfield.SL (not_dec_true sext8_ne sext8_eq)
open Brownfield.SU (dec_false)
open Brownfield.CJM (Md mini minify region mini_length)

/-! ## 1. The tests read back, and the way back to the outer loop -/

/-- A byte sign-extended to 32 bits is the constant k exactly when the byte is (k below 128; the 256 bytes by the kernel). -/
theorem rdS (k : Nat) (hk : ∀ n : Fin 256, decide (BitVec.signExtend 32 (BitVec.ofFin n : BitVec 8) = BitVec.ofNat 32 k) = decide (n.val = k)) {v : Int}
    (h0 : 0 ≤ v) (h1 : v ≤ 255) : (BitVec.signExtend 32 (BitVec.ofInt 8 v) = BitVec.ofNat 32 k) ↔ v = (k : Int) := by
  have h := SU.rd8 (f := fun x => decide (BitVec.signExtend 32 x = BitVec.ofNat 32 k)) (g := fun n => decide (n = k)) hk (BitVec.ofInt 8 v)
  have h2 := toNat8 h0 h1
  have h3 := decide_eq_decide.mp h
  rw [h3, h2]
  omega

theorem e10 {v : Int} (h : 0 ≤ v ∧ v ≤ 255) : (BitVec.signExtend 32 (BitVec.ofInt 8 v) = BitVec.ofNat 32 10) ↔ v = 10 := rdS 10 (by decide +kernel) h.1 h.2
theorem e34 {v : Int} (h : 0 ≤ v ∧ v ≤ 255) : (BitVec.signExtend 32 (BitVec.ofInt 8 v) = BitVec.ofNat 32 34) ↔ v = 34 := rdS 34 (by decide +kernel) h.1 h.2
theorem e42 {v : Int} (h : 0 ≤ v ∧ v ≤ 255) : (BitVec.signExtend 32 (BitVec.ofInt 8 v) = BitVec.ofNat 32 42) ↔ v = 42 := rdS 42 (by decide +kernel) h.1 h.2
theorem e47 {v : Int} (h : 0 ≤ v ∧ v ≤ 255) : (BitVec.signExtend 32 (BitVec.ofInt 8 v) = BitVec.ofNat 32 47) ↔ v = 47 := rdS 47 (by decide +kernel) h.1 h.2
theorem e92 {v : Int} (h : 0 ≤ v ∧ v ≤ 255) : (BitVec.signExtend 32 (BitVec.ofInt 8 v) = BitVec.ofNat 32 92) ↔ v = 92 := rdS 92 (by decide +kernel) h.1 h.2
theorem e0 {v : Int} (h : 0 ≤ v ∧ v ≤ 255) : (BitVec.signExtend 32 (BitVec.ofInt 8 v) = BitVec.ofNat 32 0) ↔ v = 0 := rdS 0 (by decide +kernel) h.1 h.2

section
variable (p : Int) (L : Nat) (Q : Atom₂ → Assn) (w j : Int) (b1 b2 b3 b4 : Bool) (g : Int → Int)

theorem c42 (H : TC p L Q 3 w j b1 b2 b3 b4 g) : TC p L Q 42 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 42 rfl rfl rfl ?_; vrunC FatC_subst
  refine goC 43 rfl rfl rfl ?_; vrunC FatC_subst
  refine goC 44 rfl rfl rfl ?_; vrunC FatC_subst
  refine goC 45 rfl rfl rfl ?_; vrunC FatC_subst
  refine goC 46 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC H rfl rfl

theorem c40 (H : TC p L Q 3 w j b1 b2 b3 b4 g) : TC p L Q 40 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 40 rfl rfl rfl ?_; vrunC FatC_subst
  refine goC 41 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC (c42 p L Q w j b1 b2 b3 b4 g H) rfl rfl

theorem c41 (H : TC p L Q 3 w j b1 b2 b3 b4 g) : TC p L Q 41 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 41 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC (c42 p L Q w j b1 b2 b3 b4 g H) rfl rfl

/-! ## 2. The block paths -/

/-- 15, 16, 17, 18: in a `//` comment, a byte that is neither a NUL nor a newline. -/
theorem lineStepB (hj0 : 0 ≤ j) (hjL : j < (L : Int)) (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255) (h0 : g (p + j) ≠ 0) (h10 : g (p + j) ≠ 10)
    (H : ∀ b1 b2 b3 b4, TC p L Q 15 w (j + 1) b1 b2 b3 b4 g) : TC p L Q 15 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 15 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => absurd ((e0 hb).1 (dec_false hc)) h0)
  refine goC 16 rfl rfl rfl ?_; vrunC FatC_subst
  refine goC 17 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc2 => ?_) (fun hc2 => absurd ((e10 hb).1 (dec_false hc2)) h10)
  refine goC 18 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC (H _ _ _ _) rfl rfl

/-- 15, 16, 17, 19, 42 to 46: the newline ends the comment, and is left to the outer loop. -/
theorem lineNlB (hj0 : 0 ≤ j) (hjL : j < (L : Int)) (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255) (h10 : g (p + j) = 10)
    (H : ∀ b1 b2 b3 b4, TC p L Q 3 w j b1 b2 b3 b4 g) : TC p L Q 15 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 15 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => absurd ((e0 hb).1 (dec_false hc)) (by omega))
  refine goC 16 rfl rfl rfl ?_; vrunC FatC_subst
  refine goC 17 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc2 => absurd ((e10 hb).2 h10) (not_dec_true hc2)) (fun hc2 => ?_)
  refine goC 19 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC (c42 p L Q w j _ _ _ _ g (H _ _ _ _)) rfl rfl

/-- 15, 17, 19, 42 to 46: the NUL ends the comment. -/
theorem lineNilB (hj0 : 0 ≤ j) (hjL : j < (L : Int)) (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255) (h0 : g (p + j) = 0)
    (H : ∀ b1 b2 b3 b4, TC p L Q 3 w j b1 b2 b3 b4 g) : TC p L Q 15 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 15 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc => absurd ((e0 hb).2 h0) (not_dec_true hc)) (fun hc => ?_)
  refine goC 17 rfl rfl rfl ?_; vrunC FatC_subst
  refine goC 19 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC (c42 p L Q w j _ _ _ _ g (H _ _ _ _)) rfl rfl

/-- 23, 24, 26, 27, 28: in a block comment, a byte that is neither a NUL nor a star. -/
theorem blockStepB (hj0 : 0 ≤ j) (hjL : j < (L : Int)) (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255) (h0 : g (p + j) ≠ 0) (h42 : g (p + j) ≠ 42)
    (H : ∀ b1 b2 b3 b4, TC p L Q 23 w (j + 1) b1 b2 b3 b4 g) : TC p L Q 23 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 23 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => absurd ((e0 hb).1 (dec_false hc)) h0)
  refine goC 24 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc2 => absurd ((e42 hb).1 (of_decide_eq_true hc2)) h42) (fun hc2 => ?_)
  refine goC 26 rfl rfl rfl ?_; vrunC FatC_subst
  refine goC 27 rfl rfl rfl ?_; vrunC FatC_subst
  refine goC 28 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC (H _ _ _ _) rfl rfl

/-- 23 to 28: a star with no slash behind it. -/
theorem blockStarB (hj0 : 0 ≤ j) (hjL : j + 1 < (L : Int)) (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255) (hb' : 0 ≤ g (p + (j + 1)) ∧ g (p + (j + 1)) ≤ 255)
    (h42 : g (p + j) = 42) (h47 : g (p + (j + 1)) ≠ 47)
    (H : ∀ b1 b2 b3 b4, TC p L Q 23 w (j + 1) b1 b2 b3 b4 g) : TC p L Q 23 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 23 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => absurd ((e0 hb).1 (dec_false hc)) (by omega))
  refine goC 24 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc2 => ?_) (fun hc2 => absurd ((e42 hb).2 h42) (of_decide_eq_false hc2))
  refine goC 25 rfl rfl rfl ?_; vrunC FatC_subst
  refine goC 26 rfl rfl rfl ?_; vrunC FatC_subst
  refine goC 27 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc3 => ?_) (fun hc3 => absurd ((e47 hb').1 (dec_false hc3)) h47)
  refine goC 28 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC (H _ _ _ _) rfl rfl

/-- 23 to 27, 29, 41 to 46: the star and the slash end the comment, and both are passed. -/
theorem blockEndB (hj0 : 0 ≤ j) (hjL : j + 1 < (L : Int)) (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255) (hb' : 0 ≤ g (p + (j + 1)) ∧ g (p + (j + 1)) ≤ 255)
    (h42 : g (p + j) = 42) (h47 : g (p + (j + 1)) = 47)
    (H : ∀ b1 b2 b3 b4, TC p L Q 3 w (j + 2) b1 b2 b3 b4 g) : TC p L Q 23 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 23 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => absurd ((e0 hb).1 (dec_false hc)) (by omega))
  refine goC 24 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc2 => ?_) (fun hc2 => absurd ((e42 hb).2 h42) (of_decide_eq_false hc2))
  refine goC 25 rfl rfl rfl ?_; vrunC FatC_subst
  refine goC 26 rfl rfl rfl ?_; vrunC FatC_subst
  refine goC 27 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc3 => absurd ((e47 hb').2 h47) (not_dec_true hc3)) (fun hc3 => ?_)
  refine goC 29 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC (c41 p L Q w (j + 2) _ _ _ _ g (H _ _ _ _)) rfl rfl

/-- What a store of the byte at the read index writes: T reads the cell as 8 bits and writes them unsigned. -/
abbrev low (v : Int) : Int := ((BitVec.ofInt 8 v).toNat : Int)

/-- 37: the byte at the read index is kept, and the string goes on. Over any cells: `str_esc` comes here with the backslash just stored. -/
theorem c37 (hw0 : 0 ≤ w) (hwL : w < (L : Int)) (hj0 : 0 ≤ j) (hjL : j < (L : Int)) (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255)
    (H : TC p L Q 32 (w + 1) (j + 1) b1 b2 b3 b4 (Function.update g (p + w) (low (g (p + j))))) : TC p L Q 37 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 37 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC H rfl rfl

/-- 32, 33, 34, 38, 40 to 46: the closing quote is kept, and the string ends. -/
theorem strEndB (hw0 : 0 ≤ w) (hwL : w < (L : Int)) (hj0 : 0 ≤ j) (hjL : j < (L : Int)) (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255) (h34 : g (p + j) = 34)
    (H : ∀ b1 b2 b3 b4, TC p L Q 3 (w + 1) (j + 1) b1 b2 b3 b4 (Function.update g (p + w) (low (g (p + j))))) : TC p L Q 32 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 32 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => absurd ((e0 hb).1 (dec_false hc)) (by omega))
  refine goC 33 rfl rfl rfl ?_; vrunC FatC_subst
  refine goC 34 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc2 => absurd ((e34 hb).2 h34) (not_dec_true hc2)) (fun hc2 => ?_)
  refine goC 38 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC (c40 p L Q (w + 1) (j + 1) _ _ _ _ _ (H _ _ _ _)) rfl rfl

/-- 32, 33, 34, 35, 37: a byte of the string that is not a NUL, a quote or a backslash is kept. -/
theorem strStepB (hw0 : 0 ≤ w) (hwL : w < (L : Int)) (hj0 : 0 ≤ j) (hjL : j < (L : Int)) (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255) (h0 : g (p + j) ≠ 0)
    (h34 : g (p + j) ≠ 34) (h92 : g (p + j) ≠ 92)
    (H : ∀ b1 b2 b3 b4, TC p L Q 32 (w + 1) (j + 1) b1 b2 b3 b4 (Function.update g (p + w) (low (g (p + j))))) : TC p L Q 32 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 32 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => absurd ((e0 hb).1 (dec_false hc)) h0)
  refine goC 33 rfl rfl rfl ?_; vrunC FatC_subst
  refine goC 34 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc2 => ?_) (fun hc2 => absurd ((e34 hb).1 (dec_false hc2)) h34)
  refine goC 35 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc3 => absurd ((e92 hb).1 (of_decide_eq_true hc3)) h92) (fun hc3 => ?_)
  exact jC (c37 p L Q w j _ _ _ _ g hw0 hwL hj0 hjL hb (H _ _ _ _)) rfl rfl

/-- 32 to 37: a backslash is kept, and the byte behind it, whatever it is. -/
theorem strEscB (hw0 : 0 ≤ w) (hwj : w ≤ j) (hjL : j + 1 < (L : Int)) (hb : 0 ≤ g (p + j) ∧ g (p + j) ≤ 255) (hb' : 0 ≤ g (p + (j + 1)) ∧ g (p + (j + 1)) ≤ 255)
    (h92 : g (p + j) = 92)
    (H : ∀ b1 b2 b3 b4, TC p L Q 32 (w + 1 + 1) (j + 1 + 1) b1 b2 b3 b4
      (Function.update (Function.update g (p + w) (low (g (p + j)))) (p + (w + 1)) (low (g (p + (j + 1)))))) : TC p L Q 32 w j b1 b2 b3 b4 g := by
  have hu : Function.update g (p + w) (low (g (p + j))) (p + (j + 1)) = g (p + (j + 1)) := Function.update_of_ne (by omega) _ _
  have hbu : 0 ≤ Function.update g (p + w) (low (g (p + j))) (p + (j + 1)) ∧ Function.update g (p + w) (low (g (p + j))) (p + (j + 1)) ≤ 255 := by rw [hu]; exact hb'
  rw [← hu] at H
  unfold TC; refine goC 32 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => absurd ((e0 hb).1 (dec_false hc)) (by omega))
  refine goC 33 rfl rfl rfl ?_; vrunC FatC_subst
  refine goC 34 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc2 => ?_) (fun hc2 => absurd ((e34 hb).1 (dec_false hc2)) (by omega))
  refine goC 35 rfl rfl rfl ?_; vrunC FatC_subst
  refine ite_cases rfl rfl (fun hc3 => ?_) (fun hc3 => absurd ((e92 hb).2 h92) (of_decide_eq_false hc3))
  refine goC 36 rfl rfl rfl ?_; vrunC FatC_subst
  exact jC (c37 p L Q (w + 1) (j + 1) _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) hbu (H _ _ _ _)) rfl rfl

end

/-! ## 3. The nine lemmas on lists -/

/-- The header's statement at one text t still to be read. -/
def At (p : Int) (s out : List Nat) (n : Nat) (m : Md) (t : List Nat) : Prop :=
  ∀ (pre K r : List Nat) (b1 b2 b3 b4 : Bool), s = pre ++ t → K.length ≤ pre.length → mini t m = some r → out = K ++ r →
    TC p (s.length + 1) (PostC p s out) n (K.length : Int) (pre.length : Int) b1 b2 b3 b4 (bufAt p (cur s K))

theorem hdr_of_at {p : Int} {s out : List Nat} {n : Nat} {m : Md} (h : ∀ t, At p s out n m t) : Hdr p s out n m :=
  fun pre t K r b1 b2 b3 b4 => h t pre K r b1 b2 b3 b4

/-- The cell i places behind the read index is the text's i-th byte still to be read, or the NUL. -/
theorem cell (p : Int) {s pre u K : List Nat} (hs : s = pre ++ u) (hK : K.length ≤ pre.length) (i : Nat) :
    bufAt p (cur s K) (p + ((pre.length : Int) + (i : Int))) = Int.ofNat ((u ++ [0]).getD i 0) := by
  have h := cur_read p s K (pre.length + i) (by omega)
  rw [show (((pre.length + i : Nat)) : Int) = (pre.length : Int) + (i : Int) from by push_cast; rfl] at h
  rw [h, hs, List.append_assoc]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem cell0 (p : Int) {s pre t K : List Nat} {c : Nat} (hs : s = pre ++ c :: t) (hK : K.length ≤ pre.length) :
    bufAt p (cur s K) (p + (pre.length : Int)) = (c : Int) := by
  have h := cell p hs hK 0
  simpa using h

theorem cell1 (p : Int) {s pre t K : List Nat} {c d : Nat} (hs : s = pre ++ c :: d :: t) (hK : K.length ≤ pre.length) :
    bufAt p (cur s K) (p + ((pre.length : Int) + 1)) = (d : Int) := by
  have h := cell p hs hK 1
  simpa using h

/-- One region, equal cells: the same statement. -/
theorem TC_congr {p : Int} {L : Nat} {Q : Atom₂ → Assn} {n : Nat} {w j : Int} {b1 b2 b3 b4 : Bool} {g g' : Int → Int}
    (hg : ∀ a, Store.InRegion a p L → g a = g' a) (H : TC p L Q n w j b1 b2 b3 b4 g') : TC p L Q n w j b1 b2 b3 b4 g :=
  pre_conseq (fun _ h => SR.regionAt_congr hg h) H

theorem low_nat {c : Nat} (h : c ≤ 255) : low (c : Int) = Int.ofNat c := by
  show ((BitVec.ofInt 8 (c : Int)).toNat : Int) = _
  rw [toNat8 (by omega) (by omega)]; simp

section
variable {p : Int} {s out : List Nat} (hT : Text s)
include hT

/-- A byte of the text: its cell, its range, and its place in the buffer. -/
theorem byte_of {pre t : List Nat} {c : Nat} (hs : s = pre ++ c :: t) : (1 ≤ c ∧ c ≤ 255) ∧ s.length = pre.length + (t.length + 1) :=
  ⟨hT c (by rw [hs]; simp), by rw [hs]; simp⟩

theorem line_step {c : Nat} {t : List Nat} (h10 : c ≠ 10) (h : At p s out 15 .line t) : At p s out 15 .line (c :: t) := by
  intro pre K r b1 b2 b3 b4 hs hK hm ho
  obtain ⟨⟨hc1, hc2⟩, hl⟩ := byte_of hT hs
  have hg := cell0 p hs hK
  refine lineStepB p _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by rw [hg]; omega) (by rw [hg]; omega) (by rw [hg]; omega) fun b1 b2 b3 b4 => ?_
  have h2 := h (pre ++ [c]) K r b1 b2 b3 b4 (by rw [hs]; simp) (by simp; omega) (by simpa [mini, h10] using hm) ho
  rwa [show (((pre ++ [c]).length : Nat) : Int) = (pre.length : Int) + 1 by simp] at h2

theorem line_nl {t : List Nat} (h : At p s out 3 .top (10 :: t)) : At p s out 15 .line (10 :: t) := by
  intro pre K r b1 b2 b3 b4 hs hK hm ho
  obtain ⟨-, hl⟩ := byte_of hT hs
  have hg := cell0 p hs hK
  exact lineNlB p _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by rw [hg]; omega) (by rw [hg]; rfl) fun b1 b2 b3 b4 =>
    h pre K r b1 b2 b3 b4 hs hK (by simpa [mini] using hm) ho

omit hT in
theorem line_nil (h : At p s out 3 .top []) : At p s out 15 .line [] := by
  intro pre K r b1 b2 b3 b4 hs hK hm ho
  have hl : s.length = pre.length := by rw [hs]; simp
  have hg : bufAt p (cur s K) (p + (pre.length : Int)) = 0 := by have := cell p hs hK 0; simpa using this
  exact lineNilB p _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by rw [hg]; omega) hg fun b1 b2 b3 b4 => h pre K r b1 b2 b3 b4 hs hK (by simpa [mini] using hm) ho

theorem block_step {c : Nat} {t : List Nat} (h42 : c ≠ 42) (h : At p s out 23 .block t) : At p s out 23 .block (c :: t) := by
  intro pre K r b1 b2 b3 b4 hs hK hm ho
  obtain ⟨⟨hc1, hc2⟩, hl⟩ := byte_of hT hs
  have hg := cell0 p hs hK
  refine blockStepB p _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by rw [hg]; omega) (by rw [hg]; omega) (by rw [hg]; omega) fun b1 b2 b3 b4 => ?_
  have h2 := h (pre ++ [c]) K r b1 b2 b3 b4 (by rw [hs]; simp) (by simp; omega) (by simpa [mini, h42] using hm) ho
  rwa [show (((pre ++ [c]).length : Nat) : Int) = (pre.length : Int) + 1 by simp] at h2

theorem block_star {d : Nat} {t : List Nat} (h47 : d ≠ 47) (h : At p s out 23 .block (d :: t)) : At p s out 23 .block (42 :: d :: t) := by
  intro pre K r b1 b2 b3 b4 hs hK hm ho
  obtain ⟨-, hl⟩ := byte_of hT hs
  have hd : 1 ≤ d ∧ d ≤ 255 := hT d (by rw [hs]; simp)
  have hg := cell0 p hs hK
  have hg1 := cell1 p hs hK
  simp only [List.length_cons] at hl
  refine blockStarB p _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by rw [hg]; omega) (by rw [hg1]; omega) (by rw [hg]; rfl) (by rw [hg1]; omega) fun b1 b2 b3 b4 => ?_
  have h2 := h (pre ++ [42]) K r b1 b2 b3 b4 (by rw [hs]; simp) (by simp; omega) (by simpa [mini, h47] using hm) ho
  have e1 : (((pre ++ [42]).length : Nat) : Int) = (pre.length : Int) + 1 := by simp
  rwa [e1] at h2

theorem block_end {t : List Nat} (h : At p s out 3 .top t) : At p s out 23 .block (42 :: 47 :: t) := by
  intro pre K r b1 b2 b3 b4 hs hK hm ho
  obtain ⟨-, hl⟩ := byte_of hT hs
  have hg := cell0 p hs hK
  have hg1 := cell1 p hs hK
  simp only [List.length_cons] at hl
  refine blockEndB p _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by rw [hg]; omega) (by rw [hg1]; omega) (by rw [hg]; rfl) (by rw [hg1]; rfl) fun b1 b2 b3 b4 => ?_
  have h2 := h (pre ++ [42, 47]) K r b1 b2 b3 b4 (by rw [hs]; simp) (by simp; omega) (by simpa [mini] using hm) ho
  have e1 : (((pre ++ [42, 47]).length : Nat) : Int) = (pre.length : Int) + 2 := by simp
  rwa [e1] at h2

/-- A kept byte: the store at the write index, read as a list. -/
theorem keep {n : Nat} {m : Md} {pre t K r : List Nat} {c : Nat} (hs : s = pre ++ c :: t) (hK : K.length ≤ pre.length) (h : At p s out n m t) (hm : mini t m = some r)
    (ho : out = K ++ c :: r) (b1 b2 b3 b4 : Bool) :
    TC p (s.length + 1) (PostC p s out) n ((K.length : Int) + 1) ((pre.length : Int) + 1) b1 b2 b3 b4
      (Function.update (bufAt p (cur s K)) (p + (K.length : Int)) (low (bufAt p (cur s K) (p + (pre.length : Int))))) := by
  obtain ⟨⟨hc1, hc2⟩, hl⟩ := byte_of hT hs
  have h2 := h (pre ++ [c]) (K ++ [c]) r b1 b2 b3 b4 (by rw [hs]; simp) (by simp; omega) hm (by rw [ho]; simp)
  rw [show (((pre ++ [c]).length : Nat) : Int) = (pre.length : Int) + 1 by simp, show (((K ++ [c]).length : Nat) : Int) = (K.length : Int) + 1 by simp] at h2
  rw [cell0 p hs hK, low_nat hc2]
  exact TC_congr (fun a ha => cur_store p s K c a ha) h2

theorem str_end {t : List Nat} (h : At p s out 3 .top t) : At p s out 32 .str (34 :: t) := by
  intro pre K r b1 b2 b3 b4 hs hK hm ho
  obtain ⟨-, hl⟩ := byte_of hT hs
  have hg := cell0 p hs hK
  obtain ⟨r', hr, rfl⟩ : ∃ r', mini t .top = some r' ∧ 34 :: r' = r := by simpa [mini] using hm
  exact strEndB p _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by rw [hg]; omega) (by rw [hg]; rfl) fun b1 b2 b3 b4 =>
    keep hT hs hK h hr ho b1 b2 b3 b4

theorem str_step {c : Nat} {t : List Nat} (h34 : c ≠ 34) (h92 : c ≠ 92) (h : At p s out 32 .str t) : At p s out 32 .str (c :: t) := by
  intro pre K r b1 b2 b3 b4 hs hK hm ho
  obtain ⟨⟨hc1, hc2⟩, hl⟩ := byte_of hT hs
  have hg := cell0 p hs hK
  obtain ⟨r', hr, rfl⟩ : ∃ r', mini t .str = some r' ∧ c :: r' = r := by simpa [mini, h34, h92] using hm
  exact strStepB p _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by rw [hg]; omega) (by rw [hg]; omega) (by rw [hg]; omega) (by rw [hg]; omega)
    fun b1 b2 b3 b4 => keep hT hs hK h hr ho b1 b2 b3 b4

theorem str_esc {c : Nat} {t : List Nat} (h : At p s out 32 .str t) : At p s out 32 .str (92 :: c :: t) := by
  intro pre K r b1 b2 b3 b4 hs hK hm ho
  obtain ⟨-, hl⟩ := byte_of hT hs
  have hc : 1 ≤ c ∧ c ≤ 255 := hT c (by rw [hs]; simp)
  have hg := cell0 p hs hK
  have hg1 := cell1 p hs hK
  simp only [List.length_cons] at hl
  obtain ⟨r', hr, rfl⟩ : ∃ r', mini t .str = some r' ∧ 92 :: c :: r' = r := by simpa [mini] using hm
  refine strEscB p _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by rw [hg]; omega) (by rw [hg1]; omega) (by rw [hg]; rfl) fun b1 b2 b3 b4 => ?_
  have h2 := h (pre ++ [92, c]) (K ++ [92, c]) r' b1 b2 b3 b4 (by rw [hs]; simp) (by simp; omega) hr (by rw [ho]; simp)
  have e2 : (((pre ++ [92, c]).length : Nat) : Int) = (pre.length : Int) + 1 + 1 := by simp; omega
  have e3 : (((K ++ [92, c]).length : Nat) : Int) = (K.length : Int) + 1 + 1 := by simp; omega
  rw [e2, e3] at h2
  rw [hg, hg1, low_nat hc.2, show low ((92 : Nat) : Int) = Int.ofNat 92 from low_nat (by decide)]
  refine TC_congr (fun a ha => ?_) h2
  have e1 := cur_store p s (K ++ [92]) c a ha
  have e4 : (((K ++ [92]).length : Nat) : Int) = (K.length : Int) + 1 := by simp
  rw [e4, List.append_assoc] at e1
  refine Eq.trans ?_ e1
  by_cases hx : a = p + ((K.length : Int) + 1)
  · rw [hx, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hx, Function.update_of_ne hx]
    exact cur_store p s K 92 a ha

end

end Brownfield.CJV

#print axioms Brownfield.CJV.line_step
#print axioms Brownfield.CJV.line_nl
#print axioms Brownfield.CJV.line_nil
#print axioms Brownfield.CJV.block_step
#print axioms Brownfield.CJV.block_star
#print axioms Brownfield.CJV.block_end
#print axioms Brownfield.CJV.str_end
#print axioms Brownfield.CJV.str_step
#print axioms Brownfield.CJV.str_esc
