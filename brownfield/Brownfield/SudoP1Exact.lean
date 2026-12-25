/-
  row 1061 (PREDICTIONS-SUDO-P1-EXACT): THE EXACT DOMAIN OF THE LOOP OF CVE-2021-3156, sudo 1.9.5p1's `unescape_packed`, over T's unmodified `--movechk` term.
  `from` is any Lf cells, `user_args` any Lu cells, `size` any number (the loop never looks at it), k any number that is not 0 as a 64-bit word.
  - Part 1: the loop as steps "from the next block to this one", for any post. The texts are row 704's (d3V, d1V, d8V to d12V); the bounds are about the cells, not about `size`, and a NUL behind a backslash is a byte like any other.
  - Part 2: a load that the store refuses, beside another region; the four doors (blocks 3, 5, 9, 10) up to their refused load; `faultise` over the steps and the doors.
  - Part 3: two inductions over the cells of `from`: where `p1Out` has a text that fits, the run returns it; else it reaches one of the doors.
  - Part 4: the claims, as sentences about runs. Part 5: RefuteUnescD6's inputs, on its own stores.
-/
import Brownfield.SudoP1Spec
import Brownfield.FaultOf
import VIRC.Converse

namespace Brownfield.SP1
open VIRC VIRL1 VIRL2
open Brownfield.SL (not_dec_true)
open Brownfield.SU (PostV unesc bsR bsR_succ bsR_end byt isSp isSp_t isSp_f1 isSp_f2 put put_snoc put_nil rd_bs rd_sp rd_ge9 rd_le13 dec_false vT bv)
open Brownfield.SD (NoZr Seg joinS put_last)
open Brownfield.TH (TripleH)
open Brownfield.TF (TripleF LoadOut loadOut_faults pre_conseqF)

/-! ## 1. The steps -/

/-- The triple from block n's entry over p1's term, with user_args's contents g, for any post Q (row 704's `TVp` has its post fixed). -/
def TQ (fr ua : Int) (Lf Lu : Nat) (ff : Int → Int) (Q : Atom₂ → Assn) (n : Nat) (sz kk sa ka : BitVec 64) (t o : Int) (g : Int → Int) : Prop :=
  Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu g) (.app FatP (sP n sz kk sa ka t o ua fr)) Q

section
variable {fr ua : Int} {Lf Lu : Nat} {ff : Int → Int} {Q : Atom₂ → Assn} {sz kk sa ka : BitVec 64} {t o : Int} {g fu : Int → Int} {P : List Nat}

/-- 3: the NUL ends the argument. -/
theorem s3_10 (ho : 0 ≤ o) (hoL : o < Lf) (h0 : byt fr ff o = 0) (H : TQ fr ua Lf Lu ff Q 10 sz kk sa ka t o g) : TQ fr ua Lf Lu ff Q 3 sz kk sa ka t o g := by
  unfold TQ at *; refine goP 3 rfl rfl rfl ?_; vrunV FatP_subst
  refine ite_cases rfl rfl (fun hc => absurd (byt_zero.1 h0) (not_dec_true hc)) (fun _ => ?_)
  exact jP H rfl rfl

/-- 3: any other byte. -/
theorem s3_4 (ho : 0 ≤ o) (hoL : o < Lf) (h0 : byt fr ff o ≠ 0) (H : TQ fr ua Lf Lu ff Q 4 sz kk sa ka t o g) : TQ fr ua Lf Lu ff Q 3 sz kk sa ka t o g := by
  unfold TQ at *; refine goP 3 rfl rfl rfl ?_; vrunV FatP_subst
  refine ite_cases rfl rfl (fun _ => ?_) (fun hc => absurd (byt_zero.2 (dec_false hc)) h0)
  exact jP H rfl rfl

/-- 4: a backslash. -/
theorem s4_5 (ho : 0 ≤ o) (hoL : o < Lf) (h9 : byt fr ff o = 92) (H : TQ fr ua Lf Lu ff Q 5 sz kk sa ka t o g) : TQ fr ua Lf Lu ff Q 4 sz kk sa ka t o g := by
  unfold TQ at *; refine goP 4 rfl rfl rfl ?_; vrunV FatP_subst
  refine ite_cases rfl rfl (fun _ => ?_) (fun hc => ?_)
  · exact jP H rfl rfl
  · exfalso
    try simp only [Int.add_zero] at hc
    have hne : byt fr ff o ≠ 92 := of_decide_eq_false ((rd_bs (BitVec.ofInt 8 (ff (fr + o)))).symm.trans hc)
    exact hne h9

/-- 4: no backslash. -/
theorem s4_9 (ho : 0 ≤ o) (hoL : o < Lf) (h9 : byt fr ff o ≠ 92) (H : TQ fr ua Lf Lu ff Q 9 sz kk sa ka t o g) : TQ fr ua Lf Lu ff Q 4 sz kk sa ka t o g := by
  unfold TQ at *; refine goP 4 rfl rfl rfl ?_; vrunV FatP_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun _ => ?_)
  · exfalso
    try simp only [Int.add_zero] at hc
    have he : byt fr ff o = 92 := of_decide_eq_true ((rd_bs (BitVec.ofInt 8 (ff (fr + o)))).symm.trans hc)
    exact h9 he
  · exact jP H rfl rfl

/-- 5, 6, 7: a space behind the backslash, which is kept. -/
theorem s5_9 (ho : 0 ≤ o) (ho1 : o + 1 < Lf) (hs : isSp (byt fr ff (o + 1)) = true) (H : TQ fr ua Lf Lu ff Q 9 sz kk sa ka t o g) : TQ fr ua Lf Lu ff Q 5 sz kk sa ka t o g := by
  unfold TQ at *; refine goP 5 rfl rfl rfl ?_; vrunV FatP_subst
  refine ite_cases rfl rfl (fun _ => ?_) (fun hc4 => ?_)
  · exact jP H rfl rfl
  · have h32 : byt fr ff (o + 1) ≠ 32 := of_decide_eq_false ((rd_sp _).symm.trans hc4)
    refine goP 6 rfl rfl rfl ?_; vrunV FatP_subst
    refine ite_cases rfl rfl (fun hc5 => ?_) (fun hc5 => ?_)
    · refine goP 7 rfl rfl rfl ?_; vrunV FatP_subst
      refine ite_cases rfl rfl (fun _ => ?_) (fun hc6 => ?_)
      · exact jP H rfl rfl
      · have h13 : ¬ byt fr ff (o + 1) ≤ 13 := of_decide_eq_false ((rd_le13 _).symm.trans hc6)
        rw [isSp_f2 h32 (by omega)] at hs
        cases hs
    · have h9 : ¬ 9 ≤ byt fr ff (o + 1) := of_decide_eq_false ((rd_ge9 _).symm.trans hc5)
      rw [isSp_f1 h32 (by omega)] at hs
      cases hs

/-- 5, 6, 7: any other byte behind the backslash, A NUL TOO: the backslash is passed over. -/
theorem s5_8 (ho : 0 ≤ o) (ho1 : o + 1 < Lf) (hs : isSp (byt fr ff (o + 1)) = false) (H : TQ fr ua Lf Lu ff Q 8 sz kk sa ka t o g) : TQ fr ua Lf Lu ff Q 5 sz kk sa ka t o g := by
  unfold TQ at *; refine goP 5 rfl rfl rfl ?_; vrunV FatP_subst
  refine ite_cases rfl rfl (fun hc4 => ?_) (fun hc4 => ?_)
  · have h32 : byt fr ff (o + 1) = 32 := of_decide_eq_true ((rd_sp _).symm.trans hc4)
    rw [h32] at hs
    exact absurd hs (by decide)
  · refine goP 6 rfl rfl rfl ?_; vrunV FatP_subst
    refine ite_cases rfl rfl (fun hc5 => ?_) (fun hc5 => ?_)
    · have h9 : 9 ≤ byt fr ff (o + 1) := of_decide_eq_true ((rd_ge9 _).symm.trans hc5)
      refine goP 7 rfl rfl rfl ?_; vrunV FatP_subst
      refine ite_cases rfl rfl (fun hc6 => ?_) (fun _ => ?_)
      · have h13 : byt fr ff (o + 1) ≤ 13 := of_decide_eq_true ((rd_le13 _).symm.trans hc6)
        rw [isSp_t h9 h13] at hs
        cases hs
      · exact jP H rfl rfl
    · exact jP H rfl rfl

/-- 8: `from++` past the backslash. -/
theorem s8_9 (ho : 0 ≤ o) (hoL : o < Lf) (H : TQ fr ua Lf Lu ff Q 9 sz kk sa ka t (o + 1) g) : TQ fr ua Lf Lu ff Q 8 sz kk sa ka t o g := by
  unfold TQ at *; refine goP 8 rfl rfl rfl ?_; vrunV FatP_subst
  exact jP H rfl rfl

/-- 9: the byte at o is written at t, WHERE THERE IS A CELL FOR IT. -/
theorem s9_3 (h0 : 0 ≤ t) (htl : t < Lu) (ho : 0 ≤ o) (hoL : o < Lf) (hP : (P.length : Int) = t)
    (H : TQ fr ua Lf Lu ff Q 3 sz kk sa ka (t + 1) (o + 1) (put ua (P ++ [byt fr ff o]) fu)) : TQ fr ua Lf Lu ff Q 9 sz kk sa ka t o (put ua P fu) := by
  unfold TQ; refine goP 9 rfl rfl rfl ?_; vrunV FatP_subst
  unfold TQ at H
  rw [put_snoc ua P fu (byt fr ff o) hP] at H
  exact jP H rfl rfl

/-- 10, 11: the space is written at t, where there is a cell for it, and one argument less is to be read. -/
theorem s10_1 (h0 : 0 ≤ t) (htl : t < Lu) (ho : 0 ≤ o) (hoL : o < Lf) (hP : (P.length : Int) = t)
    (H : TQ fr ua Lf Lu ff Q 1 sz kk sa (ka + BitVec.ofNat 64 18446744073709551615) (t + 1) (o + 1) (put ua (P ++ [32]) fu)) :
    TQ fr ua Lf Lu ff Q 10 sz kk sa ka t o (put ua P fu) := by
  unfold TQ; refine goP 10 rfl rfl rfl ?_; vrunV FatP_subst
  refine goP 11 rfl rfl rfl ?_; vrunV FatP_subst
  unfold TQ at H
  rw [put_snoc ua P fu 32 hP] at H
  exact jP H rfl rfl

/-- 1, 2: an argument is left to read. -/
theorem s1_3 {n : Nat} (hj : ka.toNat = n + 1) (H : TQ fr ua Lf Lu ff Q 3 sz kk sa ka t o g) : TQ fr ua Lf Lu ff Q 1 sz kk sa ka t o g := by
  unfold TQ at *; refine goP 1 rfl rfl rfl ?_; vrunV FatP_subst
  refine goP 2 rfl rfl rfl ?_; vrunV FatP_subst
  exact jP H rfl rfl

/-- 1: none is left. -/
theorem s1_12 (hj : ka.toNat = 0) (H : TQ fr ua Lf Lu ff Q 12 sz kk sa ka t o g) : TQ fr ua Lf Lu ff Q 1 sz kk sa ka t o g := by
  unfold TQ at *; refine goP 1 rfl rfl rfl ?_; vrunV FatP_subst
  exact jP H rfl rfl

/-- 12: `*--to = '\0'` over the last byte written, and the return. -/
theorem s12 (hS : (P.length : Int) = t) (h1 : 1 ≤ t) (ht : t ≤ Lu) :
    TQ fr ua Lf Lu ff (PostV fr ua Lf Lu ff vT (put ua (P.dropLast ++ [0]) fu)) 12 sz kk sa ka t o (put ua P fu) := by
  unfold TQ; refine goRP rfl rfl ?_; unfold pRet
  have hput := put_last ua P fu hS h1
  by_cases ht1 : t = 1
  · subst ht1; vrunV FatP_subst
    refine ret_rule' rfl (fun σ h => ⟨rfl, ?_⟩)
    obtain ⟨σ1, σ2, hd, he, h1', h2⟩ := h
    refine ⟨σ1, σ2, hd, he, h1', ?_⟩
    rw [hput]
    convert h2 using 1 <;> (funext a; simp only [Function.update_apply]; try (split_ifs <;> first | rfl | omega))
  · vrunV FatP_subst
    refine ret_rule' rfl (fun σ h => ⟨rfl, ?_⟩)
    obtain ⟨σ1, σ2, hd, he, h1', h2⟩ := h
    refine ⟨σ1, σ2, hd, he, h1', ?_⟩
    rw [hput]
    convert h2 using 1 <;> (funext a; simp only [Function.update_apply]; try (split_ifs <;> first | rfl | omega))

/-- 0: `size.addr := size`, `k.addr := k`, `to := user_args`. -/
theorem s0_1 (H : TQ fr ua Lf Lu ff Q 1 sz kk sz kk 0 0 g) : TQ fr ua Lf Lu ff Q 0 sz kk sa ka t o g := by
  unfold TQ at *; refine goP 0 rfl rfl rfl ?_; vrunV FatP_subst
  exact jP H rfl rfl

/-- The call, up to the inner loop's header. -/
theorem e0 {size k : Int} {n : Nat} (hk : (BitVec.ofInt 64 k).toNat = n + 1)
    (H : TQ fr ua Lf Lu ff Q 3 (BitVec.ofInt 64 size) (BitVec.ofInt 64 k) (BitVec.ofInt 64 size) (BitVec.ofInt 64 k) 0 0 g) :
    Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu g) (eUnescPackedP1 ua size fr k) Q := by
  rw [eUnescPackedP1_eq]
  vrunV FatP_subst
  have H0 := fun (sa ka : BitVec 64) (t o : Int) => s0_1 (sa := sa) (ka := ka) (t := t) (o := o) (s1_3 hk H)
  exact jP (H0 _ _ _ _) rfl rfl

end

/-! ## 2. The refused loads -/

/-- Reading at an index outside of a region is refused, whatever other region the precondition has. -/
theorem load_outLF {p : Int} {n : Nat} {f : Int → Int} {R : Assn} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {Q : Atom₂ → Assn} {j : Int}
    (hvs : Atom.evalL as = some [.const (.cap p), .const (.int j)]) (hj : ¬(0 ≤ j ∧ j < (n : Int)))
    (hQ : ∀ σ, (RegionAt p n f ∗ R) σ → Q (.pair (.const (.cap p)) (.const (.int j))) σ) :
    TripleF (RegionAt p n f ∗ R) (.letOp .load as τ e) Q := by
  intro σ σf hP hd _
  refine ⟨_, .refl _, as, τ, e, p, j, σ, rfl, hd, hvs, ?_, hQ σ hP⟩
  obtain ⟨σ1, σ2, -, rfl, h1, -⟩ := hP
  have hm : p ∈ σ1.R := by rw [h1.1]; simp [Finmap.mem_singleton]
  have hR : (σ1 ⊎ σ2 ⊎ σf).R.lookup p = some n := by
    show ((σ1.R ∪ σ2.R) ∪ σf.R).lookup p = _
    rw [Finmap.lookup_union_left (Finmap.mem_union.2 (Or.inl hm)), Finmap.lookup_union_left hm, h1.1]
    exact Finmap.lookup_singleton_eq
  unfold Store.load
  rw [hR]
  exact if_neg hj

theorem load_outRF {p : Int} {n : Nat} {f : Int → Int} {A : Assn} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {Q : Atom₂ → Assn} {j : Int}
    (hvs : Atom.evalL as = some [.const (.cap p), .const (.int j)]) (hj : ¬(0 ≤ j ∧ j < (n : Int)))
    (hQ : ∀ σ, (A ∗ RegionAt p n f) σ → Q (.pair (.const (.cap p)) (.const (.int j))) σ) :
    TripleF (A ∗ RegionAt p n f) (.letOp .load as τ e) Q :=
  pre_conseqF (fun _ h => sep_comm h) (load_outLF hvs hj fun σ h => hQ σ (sep_comm h))

section
variable (fr ua : Int) (Lf Lu : Nat) (ff : Int → Int) (Q : Atom₂ → Assn) (sz kk sa ka : BitVec 64) (t o : Int) (g : Int → Int)

/-- Block 3 up to its load: `while (*from)`. -/
theorem door3 : ∃ (as : List Atom₂) (τ : Ty₂) (e : Tm₂), Atom.evalL as = some [.const (.cap fr), .const (.int o)] ∧
    (Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu g) (.letOp .load as τ e) Q → TQ fr ua Lf Lu ff Q 3 sz kk sa ka t o g) := by
  apply Exists.intro; apply Exists.intro; apply Exists.intro
  refine And.intro (b := _) ?ev fun H => ?run
  case run => unfold TQ; refine goP 3 rfl rfl rfl ?_; vrunV FatP_subst; exact H
  case ev => rfl

/-- Block 5 up to its load: `isspace(from[1])`. -/
theorem door5 : ∃ (as : List Atom₂) (τ : Ty₂) (e : Tm₂), Atom.evalL as = some [.const (.cap fr), .const (.int (o + 1))] ∧
    (Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu g) (.letOp .load as τ e) Q → TQ fr ua Lf Lu ff Q 5 sz kk sa ka t o g) := by
  apply Exists.intro; apply Exists.intro; apply Exists.intro
  refine And.intro (b := _) ?ev fun H => ?run
  case run => unfold TQ; refine goP 5 rfl rfl rfl ?_; vrunV FatP_subst; exact H
  case ev => rfl

/-- Block 9 up to T's probe for `to++`, which asks for the cell that the C is about to write. -/
theorem door9 (h0 : 0 ≤ t) (ho : 0 ≤ o) (hoL : o < Lf) : ∃ (as : List Atom₂) (τ : Ty₂) (e : Tm₂), Atom.evalL as = some [.const (.cap ua), .const (.int (t + 1 - 1))] ∧
    (Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu g) (.letOp .load as τ e) Q → TQ fr ua Lf Lu ff Q 9 sz kk sa ka t o g) := by
  apply Exists.intro; apply Exists.intro; apply Exists.intro
  refine And.intro (b := _) ?ev fun H => ?run
  case run => unfold TQ; refine goP 9 rfl rfl rfl ?_; vrunV FatP_subst; exact H
  case ev => rfl

/-- Block 10 up to the same probe, for the space. -/
theorem door10 (h0 : 0 ≤ t) : ∃ (as : List Atom₂) (τ : Ty₂) (e : Tm₂), Atom.evalL as = some [.const (.cap ua), .const (.int (t + 1 - 1))] ∧
    (Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu g) (.letOp .load as τ e) Q → TQ fr ua Lf Lu ff Q 10 sz kk sa ka t o g) := by
  apply Exists.intro; apply Exists.intro; apply Exists.intro
  refine And.intro (b := _) ?ev fun H => ?run
  case run => unfold TQ; refine goP 10 rfl rfl rfl ?_; vrunV FatP_subst; exact H
  case ev => rfl

end

faultise s3_10 s3_4 s4_5 s4_9 s5_9 s5_8 s8_9 s9_3 s10_1 s1_3 s0_1 e0
faultise door3 door5 door9 door10

/-- What is said of the refused load: it is of the first cell behind `from`, or of the first cell behind `user_args`, and `from` is as it was. -/
def Behind2 (fr ua : Int) (Lf Lu : Nat) (ff : Int → Int) : Atom₂ → Assn := fun v σ =>
  (v = .pair (.const (.cap fr)) (.const (.int (Lf : Int))) ∨ v = .pair (.const (.cap ua)) (.const (.int (Lu : Int)))) ∧
    ∃ g, (RegionAt fr Lf ff ∗ RegionAt ua Lu g) σ

section
variable {fr ua : Int} {Lf Lu : Nat} {ff : Int → Int} {sz kk sa ka : BitVec 64} {t o : Int} {g : Int → Int}

theorem out3 (h : o = Lf) : TQ.flt fr ua Lf Lu ff (Behind2 fr ua Lf Lu ff) 3 sz kk sa ka t o g := by
  obtain ⟨as, τ, e, h1, h2⟩ := door3.flt fr ua Lf Lu ff (Behind2 fr ua Lf Lu ff) sz kk sa ka t o g
  exact h2 (load_outLF h1 (by omega) fun σ hσ => ⟨Or.inl (by rw [h]), g, hσ⟩)

theorem out5 (h : o + 1 = Lf) : TQ.flt fr ua Lf Lu ff (Behind2 fr ua Lf Lu ff) 5 sz kk sa ka t o g := by
  obtain ⟨as, τ, e, h1, h2⟩ := door5.flt fr ua Lf Lu ff (Behind2 fr ua Lf Lu ff) sz kk sa ka t o g
  exact h2 (load_outLF h1 (by omega) fun σ hσ => ⟨Or.inl (by rw [h]), g, hσ⟩)

theorem out9 (h0 : 0 ≤ t) (ho : 0 ≤ o) (hoL : o < Lf) (h : t = Lu) : TQ.flt fr ua Lf Lu ff (Behind2 fr ua Lf Lu ff) 9 sz kk sa ka t o g := by
  obtain ⟨as, τ, e, h1, h2⟩ := door9.flt fr ua Lf Lu ff (Behind2 fr ua Lf Lu ff) sz kk sa ka t o g h0 ho hoL
  exact h2 (load_outRF h1 (by omega) fun σ hσ => ⟨Or.inr (by rw [show t + 1 - 1 = (Lu : Int) by omega]), g, hσ⟩)

theorem out10 (h0 : 0 ≤ t) (h : t = Lu) : TQ.flt fr ua Lf Lu ff (Behind2 fr ua Lf Lu ff) 10 sz kk sa ka t o g := by
  obtain ⟨as, τ, e, h1, h2⟩ := door10.flt fr ua Lf Lu ff (Behind2 fr ua Lf Lu ff) sz kk sa ka t o g h0
  exact h2 (load_outRF h1 (by omega) fun σ hσ => ⟨Or.inr (by rw [show t + 1 - 1 = (Lu : Int) by omega]), g, hσ⟩)

end

/-! ## 3. The two inductions -/

/-- **The runs that return:** P is written, `p1Out` gives R for what is left of `from`, and P ++ R fits. -/
theorem safe3 {fr ua : Int} {Lf Lu : Nat} {ff fu : Int → Int} {S : List Nat} (hSL : S.length ≤ Lu) (sz kk sa : BitVec 64) :
    ∀ (m : Nat) (t o : Int) (P R : List Nat) (ka : BitVec 64) (n : Nat), m = ((Lf : Int) - o).toNat → 0 ≤ o → o ≤ Lf → (P.length : Int) = t → ka.toNat = n + 1 →
      p1Out (bsR fr ff Lf o) (n + 1) = some R → P ++ R = S →
      TQ fr ua Lf Lu ff (PostV fr ua Lf Lu ff vT (put ua (S.dropLast ++ [0]) fu)) 3 sz kk sa ka t o (put ua P fu) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t o P R ka n hm ho hoL' hP hka hp hall
    have hlen : P.length + R.length = S.length := by rw [← hall, List.length_append]
    rcases Int.lt_or_eq_of_le hoL' with hoL | hoe
    · have hr := bsR_succ fr ff Lf o hoL
      rw [hr] at hp
      by_cases h0 : byt fr ff o = 0
      · rw [h0, p1Out_nul] at hp
        obtain ⟨s, hs, rfl⟩ := map_some hp
        rw [List.length_cons] at hlen
        have hka' : (ka + BitVec.ofNat 64 18446744073709551615).toNat = n := by rw [toNat_dec64 ka (by omega)]; omega
        refine s3_10 ho hoL h0 (s10_1 (by omega) (by omega) ho hoL hP ?_)
        cases n with
        | zero =>
          rw [p1Out_zero] at hs
          obtain rfl := Option.some.inj hs
          subst hall
          exact s1_12 hka' (s12 (by simp; omega) (by omega) (by omega))
        | succ n =>
          exact s1_3 hka' (ih _ (by omega) (t + 1) (o + 1) (P ++ [32]) s _ n rfl (by omega) (by omega) (by simp; omega) hka' hs
            (by rw [List.append_assoc, List.singleton_append]; exact hall))
      · by_cases h9 : byt fr ff o = 92
        · rcases Int.lt_or_eq_of_le (show o + 1 ≤ (Lf : Int) by omega) with ho1 | ho1
          · have hr1 := bsR_succ fr ff Lf (o + 1) ho1
            rw [h9, hr1] at hp
            cases hc : isSp (byt fr ff (o + 1)) with
            | true =>
              rw [p1Out_sp hc, ← hr1] at hp
              obtain ⟨s, hs, rfl⟩ := map_some hp
              rw [List.length_cons] at hlen
              exact s3_4 ho hoL h0 (s4_5 ho hoL h9 (s5_9 ho ho1 hc (s9_3 (by omega) (by omega) ho hoL hP
                (ih _ (by omega) (t + 1) (o + 1) (P ++ [byt fr ff o]) s ka n rfl (by omega) (by omega) (by simp; omega) hka hs
                  (by rw [h9, List.append_assoc, List.singleton_append]; exact hall)))))
            | false =>
              rw [p1Out_esc hc] at hp
              obtain ⟨s, hs, rfl⟩ := map_some hp
              rw [List.length_cons] at hlen
              exact s3_4 ho hoL h0 (s4_5 ho hoL h9 (s5_8 ho ho1 hc (s8_9 ho hoL (s9_3 (by omega) (by omega) (by omega) ho1 hP
                (ih _ (by omega) (t + 1) (o + 1 + 1) (P ++ [byt fr ff (o + 1)]) s ka n rfl (by omega) (by omega) (by simp; omega) hka hs
                  (by rw [List.append_assoc, List.singleton_append]; exact hall))))))
          · exfalso
            rw [h9, ho1, bsR_end, p1Out_bs_end] at hp
            cases hp
        · rw [p1Out_keep h0 h9] at hp
          obtain ⟨s, hs, rfl⟩ := map_some hp
          rw [List.length_cons] at hlen
          exact s3_4 ho hoL h0 (s4_9 ho hoL h9 (s9_3 (by omega) (by omega) ho hoL hP
            (ih _ (by omega) (t + 1) (o + 1) (P ++ [byt fr ff o]) s ka n rfl (by omega) (by omega) (by simp; omega) hka hs
              (by rw [List.append_assoc, List.singleton_append]; exact hall))))
    · exfalso
      rw [hoe, bsR_end, p1Out_nil] at hp
      cases hp

/-- **The runs that fault:** P is written, and `p1Out` gives nothing for what is left of `from`, or a text that does not fit behind P. -/
theorem fault3 {fr ua : Int} {Lf Lu : Nat} {ff fu : Int → Int} (sz kk sa : BitVec 64) :
    ∀ (m : Nat) (t o : Int) (P : List Nat) (ka : BitVec 64) (n : Nat), m = ((Lf : Int) - o).toNat → 0 ≤ o → o ≤ Lf → (P.length : Int) = t → t ≤ Lu → ka.toNat = n + 1 →
      (∀ R, p1Out (bsR fr ff Lf o) (n + 1) = some R → Lu < P.length + R.length) →
      TQ.flt fr ua Lf Lu ff (Behind2 fr ua Lf Lu ff) 3 sz kk sa ka t o (put ua P fu) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t o P ka n hm ho hoL' hP htL hka hp
    rcases Int.lt_or_eq_of_le hoL' with hoL | hoe
    · have hr := bsR_succ fr ff Lf o hoL
      by_cases h0 : byt fr ff o = 0
      · refine s3_10.flt ho hoL h0 ?_
        rcases Int.lt_or_eq_of_le htL with htl | hte
        · have hka' : (ka + BitVec.ofNat 64 18446744073709551615).toNat = n := by rw [toNat_dec64 ka (by omega)]; omega
          refine s10_1.flt (by omega) htl ho hoL hP ?_
          cases n with
          | zero =>
            exfalso
            have i := hp [32] (by rw [hr, h0, p1Out_nul, p1Out_zero]; first | done | rfl)
            simp only [List.length_cons, List.length_nil] at i
            omega
          | succ n =>
            exact s1_3.flt hka' (ih _ (by omega) (t + 1) (o + 1) (P ++ [32]) _ n rfl (by omega) (by omega) (by simp; omega) (by omega) hka' (fun R hR => by
              have i := hp (32 :: R) (by rw [hr, h0, p1Out_nul, hR]; first | done | rfl)
              simp only [List.length_append, List.length_cons, List.length_nil] at i ⊢
              omega))
        · exact out10 (by omega) hte
      · by_cases h9 : byt fr ff o = 92
        · rcases Int.lt_or_eq_of_le (show o + 1 ≤ (Lf : Int) by omega) with ho1 | ho1
          · have hr1 := bsR_succ fr ff Lf (o + 1) ho1
            cases hc : isSp (byt fr ff (o + 1)) with
            | true =>
              refine s3_4.flt ho hoL h0 (s4_5.flt ho hoL h9 (s5_9.flt ho ho1 hc ?_))
              rcases Int.lt_or_eq_of_le htL with htl | hte
              · exact s9_3.flt (by omega) htl ho hoL hP (ih _ (by omega) (t + 1) (o + 1) (P ++ [byt fr ff o]) ka n rfl (by omega) (by omega) (by simp; omega) (by omega) hka (fun R hR => by
                  have i := hp (92 :: R) (by rw [hr, h9, hr1, p1Out_sp hc, ← hr1, hR]; first | done | rfl)
                  simp only [List.length_append, List.length_cons, List.length_nil] at i ⊢
                  omega))
              · exact out9 (by omega) ho hoL hte
            | false =>
              refine s3_4.flt ho hoL h0 (s4_5.flt ho hoL h9 (s5_8.flt ho ho1 hc (s8_9.flt ho hoL ?_)))
              rcases Int.lt_or_eq_of_le htL with htl | hte
              · exact s9_3.flt (by omega) htl (by omega) ho1 hP (ih _ (by omega) (t + 1) (o + 1 + 1) (P ++ [byt fr ff (o + 1)]) ka n rfl (by omega) (by omega) (by simp; omega) (by omega) hka (fun R hR => by
                  have i := hp (byt fr ff (o + 1) :: R) (by rw [hr, h9, hr1, p1Out_esc hc, hR]; first | done | rfl)
                  simp only [List.length_append, List.length_cons, List.length_nil] at i ⊢
                  omega))
              · exact out9 (by omega) (by omega) ho1 hte
          · exact s3_4.flt ho hoL h0 (s4_5.flt ho hoL h9 (out5 ho1))
        · refine s3_4.flt ho hoL h0 (s4_9.flt ho hoL h9 ?_)
          rcases Int.lt_or_eq_of_le htL with htl | hte
          · exact s9_3.flt (by omega) htl ho hoL hP (ih _ (by omega) (t + 1) (o + 1) (P ++ [byt fr ff o]) ka n rfl (by omega) (by omega) (by simp; omega) (by omega) hka (fun R hR => by
              have i := hp (byt fr ff o :: R) (by rw [hr, p1Out_keep h0 h9, hR]; first | done | rfl)
              simp only [List.length_append, List.length_cons, List.length_nil] at i ⊢
              omega))
          · exact out9 (by omega) ho hoL hte
    · exact out3 hoe

/-- The call, where `p1Out` has a text that fits: the partial claim. -/
theorem p1_claim {ua fr size k : Int} {Lu Lf : Nat} {fu ff : Int → Int} {S : List Nat} (hk : (BitVec.ofInt 64 k).toNat ≠ 0)
    (hS : p1Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat = some S) (hL : S.length ≤ Lu) :
    Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescPackedP1 ua size fr k) (PostV fr ua Lf Lu ff vT (put ua (S.dropLast ++ [0]) fu)) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hn' : (BitVec.ofInt 64 k).toNat = n + 1 := hn
  rw [hn'] at hS
  have H := safe3 (ua := ua) (fu := fu) hL (BitVec.ofInt 64 size) (BitVec.ofInt 64 k) (BitVec.ofInt 64 size) _ 0 0 [] S (BitVec.ofInt 64 k) n rfl (Int.le_refl 0) (by omega) (by simp) hn' hS
    (List.nil_append _)
  rw [put_nil] at H
  exact e0 hn' H

totalise p1_claim

/-- The call, where it has none: the run reaches a refused load. -/
theorem p1_fault {ua fr size k : Int} {Lu Lf : Nat} {fu ff : Int → Int} (hk : (BitVec.ofInt 64 k).toNat ≠ 0)
    (h : ¬ ∃ S, p1Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat = some S ∧ S.length ≤ Lu) :
    TripleF (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescPackedP1 ua size fr k) (Behind2 fr ua Lf Lu ff) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hn' : (BitVec.ofInt 64 k).toNat = n + 1 := hn
  rw [hn'] at h
  have H := fault3 (fr := fr) (ua := ua) (Lf := Lf) (Lu := Lu) (ff := ff) (fu := fu) (BitVec.ofInt 64 size) (BitVec.ofInt 64 k) (BitVec.ofInt 64 size) _ 0 0 [] (BitVec.ofInt 64 k) n rfl
    (Int.le_refl 0) (by omega) (by simp) (by omega) hn' (fun R hR => by
      have hl : ¬ R.length ≤ Lu := fun hl => h ⟨R, hR, hl⟩
      simp only [List.length_nil]
      omega)
  rw [put_nil] at H
  exact e0.flt hn' H

/-- Two states of one run that have no step are the same state. -/
theorem stuck_unique {c x y : Config} (hx : Steps₂ c x) (hy : Steps₂ c y) (nx : ∀ z, ¬ Step₂ x z) (ny : ∀ z, ¬ Step₂ y z) : x = y := by
  induction hx with
  | refl c =>
    cases hy with
    | refl => rfl
    | step h _ => exact absurd h (nx _)
  | step h1 _ ih =>
    cases hy with
    | refl => exact absurd h1 (ny _)
    | step h1' h2' =>
      obtain rfl := step₂_det h1 h1'
      exact ih h2' nx

/-! ## 4. The claims, about runs -/

section
variable (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (hk : (BitVec.ofInt 64 k).toNat ≠ 0)
  (σ : Store) (hσ : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hw : Store.WF σ)
include hk hσ hw

/-- **Where `p1Out` has a text S that fits:** no state of the run faults, and it returns `user_args`, with `from` as it was and with S in `user_args`, its last byte made a NUL. -/
theorem p1_runs (S : List Nat) (hS : p1Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat = some S) (hL : S.length ≤ Lu) :
    (∀ c, Steps₂ (eUnescPackedP1 ua size fr k, σ) c → ¬ Faults c) ∧
    ∃ a σ', Steps₂ (eUnescPackedP1 ua size fr k, σ) (.ret a, σ') ∧ Atom.eval a = some vT ∧ (RegionAt fr Lf ff ∗ RegionAt ua Lu (put ua (S.dropLast ++ [0]) fu)) σ' := by
  have hd : Store.Disj σ Store.empty := disj_symm (disj_empty_left σ)
  have hw' : Store.WF (σ ⊎ Store.empty) := by rwa [store_empty_union_right]
  obtain ⟨h1, h2⟩ := p1_claim.tot (ua := ua) (size := size) (fu := fu) hk hS hL
  obtain ⟨hsafe, hpost⟩ := h1 σ Store.empty hσ hd hw'
  obtain ⟨a, σ', hs⟩ := h2 σ Store.empty hσ hd hw'
  obtain ⟨v, σq, hv, -, he, -, hval, hreg⟩ := hpost a σ' hs
  rw [store_empty_union_right] at hsafe hs he
  subst he
  exact ⟨hsafe, a, _, hs, by rw [hv, hval], hreg⟩

theorem p1_fault_run (h : ¬ ∃ S, p1Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat = some S ∧ S.length ≤ Lu) :
    ∃ c, Steps₂ (eUnescPackedP1 ua size fr k, σ) c ∧ LoadOut (Behind2 fr ua Lf Lu ff) Store.empty c := by
  have h0 := p1_fault (ua := ua) (size := size) (fu := fu) hk h
  have h1 := h0 σ Store.empty hσ (disj_symm (disj_empty_left σ)) (by rwa [store_empty_union_right])
  rwa [store_empty_union_right] at h1

/-- **THE EXACT DOMAIN, for any `from` and any `user_args`:** no state of the run faults if and only if `p1Out` has a text, and it fits. -/
theorem p1_safe_iff : (∀ c, Steps₂ (eUnescPackedP1 ua size fr k, σ) c → ¬ Faults c) ↔
    ∃ S, p1Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat = some S ∧ S.length ≤ Lu := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨c, h1, h2⟩ := p1_fault_run ua fr size k Lu Lf fu ff hk σ hσ hw hn
    exact h c h1 (loadOut_faults h2)
  · rintro ⟨S, hS, hL⟩
    exact (p1_runs ua fr size k Lu Lf fu ff hk σ hσ hw S hS hL).1

/-- **There is one kind of fault:** every state of the run that faults is a refused load of the FIRST cell behind `from` or behind `user_args`. (Behind `user_args` that load is T's probe for `to++`; the C writes there.) -/
theorem p1_fault_is_behind (c : Config) (hs : Steps₂ (eUnescPackedP1 ua size fr k, σ) c) (hc : Faults c) :
    ∃ as τ e q j σ' g, c = (.letOp .load as τ e, σ') ∧ Atom.evalL as = some [.const (.cap q), .const (.int j)] ∧
      (q = fr ∧ j = (Lf : Int) ∨ q = ua ∧ j = (Lu : Int)) ∧ (RegionAt fr Lf ff ∗ RegionAt ua Lu g) σ' := by
  have hn : ¬ ∃ S, p1Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat = some S ∧ S.length ≤ Lu := fun ⟨S, hS, hL⟩ =>
    (p1_runs ua fr size k Lu Lf fu ff hk σ hσ hw S hS hL).1 c hs hc
  obtain ⟨c', hs', hc'⟩ := p1_fault_run ua fr size k Lu Lf fu ff hk σ hσ hw hn
  obtain rfl := stuck_unique hs hs' hc.2 (loadOut_faults hc').2
  obtain ⟨as, τ, e, q, j, σ', he, -, hvs, -, hb, g, hg⟩ := hc'
  refine ⟨as, τ, e, q, j, σ', g, by rw [he, store_empty_union_right], hvs, ?_, hg⟩
  rcases hb with hb | hb
  · injection hb with h1 h2
    injection h1 with h1; injection h1 with h1
    injection h2 with h2; injection h2 with h2
    exact Or.inl ⟨h1, h2⟩
  · injection hb with h1 h2
    injection h1 with h1; injection h1 with h1
    injection h2 with h2; injection h2 with h2
    exact Or.inr ⟨h1, h2⟩

/-- A run that returns has a text that fits. -/
theorem p1_text {a : Atom₂} {σ' : Store} (hs : Steps₂ (eUnescPackedP1 ua size fr k, σ) (.ret a, σ')) :
    ∃ S, p1Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat = some S ∧ S.length ≤ Lu := by
  by_contra hn
  obtain ⟨c, h1, h2⟩ := p1_fault_run ua fr size k Lu Lf fu ff hk σ hσ hw hn
  have hf := loadOut_faults h2
  obtain rfl := stuck_unique hs h1 (fun _ hz => step₂_ret_none hz) hf.2
  exact hf.1 True.intro

end

/-- Two readings of one region of one store. -/
theorem right_cells {A A' : Assn} {p : Int} {n : Nat} {f f' : Int → Int} {σ : Store} (h : (A ∗ RegionAt p n f) σ) (h' : (A' ∗ RegionAt p n f') σ) {a : Int}
    (ha : Store.InRegion a p n) : f a = f' a := by
  have key : ∀ (B : Assn) (g : Int → Int), (B ∗ RegionAt p n g) σ → σ.H.lookup a = some (g a) := by
    intro B g h
    obtain ⟨σ1, σ2, hd, he, -, h2⟩ := h
    have hl : σ2.H.lookup a = some (g a) := by rw [h2.2 a, if_pos ha]
    have hm : a ∈ σ2.H := Finmap.mem_iff.2 ⟨_, hl⟩
    have hn : a ∉ σ1.H := fun h => hd.1 a h hm
    rw [he]
    show (σ1.H ∪ σ2.H).lookup a = _
    rw [Finmap.lookup_union_right hn, hl]
  exact Option.some.inj ((key A f h).symm.trans (key A' f' h'))

/-- The cell of `put` where a text goes on with v. -/
theorem put_at (ua : Int) (u w : List Nat) (v : Nat) (fu : Int → Int) : put ua (u ++ v :: w) fu (ua + (u.length : Int)) = (v : Int) := by
  have hv : (u ++ v :: w).getD u.length 0 = v := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    first | done | rfl
  have hc : ua ≤ ua + (u.length : Int) ∧ ua + (u.length : Int) < ua + ((u ++ v :: w).length : Int) := by
    rw [List.length_append, List.length_cons]
    omega
  show (if ua ≤ ua + (u.length : Int) ∧ ua + (u.length : Int) < ua + ((u ++ v :: w).length : Int) then
    (((u ++ v :: w).getD (ua + (u.length : Int) - ua).toNat 0 : Nat) : Int) else fu (ua + (u.length : Int))) = _
  rw [if_pos hc, show (ua + (u.length : Int) - ua).toNat = u.length by omega, hv]

theorem dropLast_mid (u : List Nat) (v : Nat) {x : List Nat} (hx : x ≠ []) : (u ++ v :: x).dropLast ++ [0] = u ++ v :: (x.dropLast ++ [0]) := by
  rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_cons_of_ne_nil hx, List.append_assoc, List.cons_append]

theorem k_ne (k : Int) (zs : List Int) (hz : (BitVec.ofInt 64 k).toNat = zs.length) (hne : zs ≠ []) : (BitVec.ofInt 64 k).toNat ≠ 0 := by
  rw [hz]
  exact fun h => hne (List.eq_nil_of_length_eq_zero h)

section
variable (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (zs : List Int) (hz : (BitVec.ofInt 64 k).toNat = zs.length) (hne : zs ≠ []) (hseg : Seg fr Lf ff 0 zs)

include hz hne hseg

/-- Row 704's theorem, an instance, with one premise less: nothing is asked of `size`. -/
theorem p1_value (hnb : NoBug fr ff 0 zs) (hL : (joinS fr ff 0 zs).length ≤ Lu) :
    Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescPackedP1 ua size fr k) (PostV fr ua Lf Lu ff vT (put ua ((joinS fr ff 0 zs).dropLast ++ [0]) fu)) :=
  p1_claim (k_ne k zs hz hne) (by rw [hz]; exact join_clean fr Lf ff zs 0 hseg hnb) hL

variable (σ : Store) (hσ : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hw : Store.WF σ)
include hσ hw

/-- **WITH EXACTLY ITS k ARGUMENTS IN `from`, the loop is safe if and only if no argument ends in an unescaped backslash and the right text fits.** -/
theorem p1_exact_iff (hend : endOf 0 zs = (Lf : Int)) : (∀ c, Steps₂ (eUnescPackedP1 ua size fr k, σ) c → ¬ Faults c) ↔
    NoBug fr ff 0 zs ∧ (joinS fr ff 0 zs).length ≤ Lu := by
  refine (p1_safe_iff ua fr size k Lu Lf fu ff (k_ne k zs hz hne) σ hσ hw).trans ?_
  rw [hz]
  constructor
  · rintro ⟨S, hS, hL⟩
    by_cases hb : NoBug fr ff 0 zs
    · rw [join_clean fr Lf ff zs 0 hseg hb] at hS
      obtain rfl := Option.some.inj hS
      exact ⟨hb, hL⟩
    · rw [exact_none fr Lf ff zs 0 hseg hend hb] at hS
      cases hS
  · rintro ⟨hb, hL⟩
    exact ⟨_, join_clean fr Lf ff zs 0 hseg hb, hL⟩

/-- **WHATEVER LIES BEHIND THE k ARGUMENTS, the loop returns with the RIGHT text in `user_args` if and only if no argument ends in an unescaped backslash and that text fits.** Else it faults or returns another text. -/
theorem p1_right_iff : (∃ a σ', Steps₂ (eUnescPackedP1 ua size fr k, σ) (.ret a, σ') ∧
      (RegionAt fr Lf ff ∗ RegionAt ua Lu (put ua ((joinS fr ff 0 zs).dropLast ++ [0]) fu)) σ') ↔
    NoBug fr ff 0 zs ∧ (joinS fr ff 0 zs).length ≤ Lu := by
  have hk := k_ne k zs hz hne
  constructor
  · rintro ⟨a, σ', hs, hr⟩
    obtain ⟨S, hS, hL⟩ := p1_text ua fr size k Lu Lf fu ff hk σ hσ hw hs
    obtain ⟨-, a', σ2, hs2, -, hr2⟩ := p1_runs ua fr size k Lu Lf fu ff hk σ hσ hw S hS hL
    have e := stuck_unique hs hs2 (fun _ hz => step₂_ret_none hz) (fun _ hz => step₂_ret_none hz)
    have e2 : σ' = σ2 := congrArg Prod.snd e
    subst e2
    rw [hz] at hS
    by_cases hb : NoBug fr ff 0 zs
    · rw [join_clean fr Lf ff zs 0 hseg hb] at hS
      obtain rfl := Option.some.inj hS
      exact ⟨hb, hL⟩
    · exfalso
      obtain ⟨u, x, y, rfl, h2, hx, hy⟩ := wrong_text fr Lf ff zs 0 S hseg hb hS
      rw [List.length_append, List.length_cons] at hL
      have i := right_cells hr hr2 (a := ua + (u.length : Int)) (by unfold Store.InRegion; constructor <;> omega)
      rw [h2, dropLast_mid u 92 hy, dropLast_mid u 0 hx, put_at, put_at] at i
      exact absurd i (by decide)
  · rintro ⟨hb, hL⟩
    obtain ⟨-, a, σ', hs, -, hr⟩ := p1_runs ua fr size k Lu Lf fu ff hk σ hσ hw _ (by rw [hz]; exact join_clean fr Lf ff zs 0 hseg hb) hL
    exact ⟨a, σ', hs, hr⟩

end

/-! ## 5. RefuteUnescD6's inputs, on its stores -/

section
open Brownfield.SR (pre_of wst byteF)
open Brownfield.SRD (bV1 bV2 kV1 kV2 LuV1 LuV2 zsV2 preV1 preV2)

/-- `\` NUL `x` NUL, k = 2, four cells: exactly two arguments, and the first is a lone backslash. The loop reads behind `from`. -/
theorem p1_V1 : ¬ ∀ c, Steps₂ (eUnescPackedP1 bV1.length LuV1 0 kV1, wst bV1 LuV1) c → ¬ Faults c := by
  intro h
  obtain ⟨S, hS, -⟩ := (p1_safe_iff bV1.length 0 LuV1 kV1 LuV1 bV1.length (fun _ => 0) (byteF bV1) (by decide) _ preV1.1 preV1.2).1 h
  have hc : p1Out (bsR 0 (byteF bV1) (bV1.length : Nat) 0) (BitVec.ofInt 64 kV1).toNat = none := by decide +kernel
  cases hc.symm.trans hS

/-- The same with `AAAA` NUL behind it: there is a text, of 8 bytes, and four cells for it. -/
theorem p1_V2 : ¬ ∀ c, Steps₂ (eUnescPackedP1 bV2.length LuV2 0 kV2, wst bV2 LuV2) c → ¬ Faults c := by
  intro h
  obtain ⟨S, hS, hL⟩ := (p1_safe_iff bV2.length 0 LuV2 kV2 LuV2 bV2.length (fun _ => 0) (byteF bV2) (by decide) _ preV2.1 preV2.2).1 h
  have hc : p1Out (bsR 0 (byteF bV2) (bV2.length : Nat) 0) (BitVec.ofInt 64 kV2).toNat = some [0, 120, 32, 65, 65, 65, 65, 32] := by decide +kernel
  obtain rfl := Option.some.inj (hS.symm.trans hc)
  exact absurd hL (by decide)

theorem preV2w : (RegionAt 0 bV2.length (byteF bV2) ∗ RegionAt bV2.length 10 (fun _ => 0)) (wst bV2 10) ∧ Store.WF (wst bV2 10) :=
  pre_of bV2 10 (by decide) (by decide) rfl rfl (by decide) (by decide)

/-- **And with ten cells it returns a WRONG text:** NUL `x` space `AAAA` NUL. -/
theorem p1_V2_wrong : ∃ a σ', Steps₂ (eUnescPackedP1 bV2.length 10 0 kV2, wst bV2 10) (.ret a, σ') ∧ Atom.eval a = some vT ∧
    (RegionAt 0 bV2.length (byteF bV2) ∗ RegionAt bV2.length 10 (put bV2.length [0, 120, 32, 65, 65, 65, 65, 0] (fun _ => 0))) σ' :=
  (p1_runs bV2.length 0 10 kV2 10 bV2.length (fun _ => 0) (byteF bV2) (by decide) _ preV2w.1 preV2w.2 [0, 120, 32, 65, 65, 65, 65, 32] (by decide +kernel) (by decide)).2

/-- The right one is backslash, space, `x`, NUL. -/
example : (joinS 0 (byteF bV2) 0 zsV2).dropLast ++ [0] = [92, 32, 120, 0] := by decide +kernel

end

end Brownfield.SP1

#print axioms Brownfield.SP1.p1_runs
#print axioms Brownfield.SP1.p1_safe_iff
#print axioms Brownfield.SP1.p1_fault_is_behind
#print axioms Brownfield.SP1.p1_exact_iff
#print axioms Brownfield.SP1.p1_right_iff
#print axioms Brownfield.SP1.p1_value
#print axioms Brownfield.SP1.p1_V1
#print axioms Brownfield.SP1.p1_V2
#print axioms Brownfield.SP1.p1_V2_wrong
