/-
  row 1062: the non-author read of rows 1061, 1064 and 1065. Written before its build. Nothing imports this file.
  What the read asks of the statements, put as theorems:
  1. `seg_of_count`, `text_cases`: a text of `p1Out` for k arguments means that `from` HOLDS k arguments, so "S is never the right text where one of them hits the bug" is about every such S, and not only where somebody has given the ends of the arguments.
  2. `p1_right_cells_iff`: `p1_right_iff` compares all Lu cells of `user_args`, those behind the text too. The same with the cells of the TEXT alone, whatever lies behind it.
  3. `p1_safe_iff_frame`, `p1j_safe_iff_frame`: the exact domain with any frame, as `Triple` has it. The published ones are of a store with the two buffers and nothing else.
  4. `wf_both`: a well-formed store has no empty buffer, so Lf and Lu are at least 1 in every one of the claims.
  5. Closed instances of `p1_exact_iff` and `p1_right_iff`, on either side: they had none.
  6. `bug_returned`: `p1_bug_cells` says "at some step"; here the machine HAS RETURNED at that step.
  7. `p1_x86j_any_out_from`: at the machine the cells of `from` are as they were, too.
  PREDICTED: all are provable from what the two files export, with no block run again.
-/
import Brownfield.S2B.ClosedBug

namespace Brownfield.R1062
open VIRC VIRL1 VIRL2 Brownfield
open Brownfield.SU (bsR bsR_succ byt put vT)
open Brownfield.SD (NoZr Seg joinS)
open Brownfield.SP1

/-! ## 1. A text means that the k arguments are there -/

theorem first_zero (fr : Int) (Lf : Nat) (ff : Int → Int) : ∀ (m : Nat) (o : Int), m = ((Lf : Int) - o).toNat → 0 < (bsR fr ff Lf o).count 0 →
    ∃ z, o ≤ z ∧ z < (Lf : Int) ∧ BitVec.ofInt 8 (ff (fr + z)) = 0 ∧ NoZr fr ff o z
  | 0, o, hm, h => by
    have he : bsR fr ff Lf o = [] := by unfold bsR; rw [← hm]; rfl
    rw [he] at h
    simp at h
  | m + 1, o, hm, h => by
    by_cases h0 : byt fr ff o = 0
    · exact ⟨o, Int.le_refl o, by omega, byt_zero.1 h0, fun j h1 h2 => by omega⟩
    · rw [bsR_succ fr ff Lf o (by omega), List.count_cons_of_ne h0] at h
      obtain ⟨z, h1, h2, h3, h4⟩ := first_zero fr Lf ff m (o + 1) (by omega) h
      refine ⟨z, by omega, h2, h3, fun j hj1 hj2 => ?_⟩
      rcases Int.lt_or_eq_of_le hj1 with hj | hj
      · exact h4 j (by omega) hj2
      · subst hj
        exact fun hc => h0 (byt_zero.2 hc)

/-- k NULs are the ends of k arguments. -/
theorem seg_of_count (fr : Int) (Lf : Nat) (ff : Int → Int) : ∀ (k : Nat) (o : Int), k ≤ (bsR fr ff Lf o).count 0 → ∃ zs, zs.length = k ∧ Seg fr Lf ff o zs
  | 0, _, _ => ⟨[], rfl, trivial⟩
  | k + 1, o, h => by
    obtain ⟨z, h1, h2, h3, h4⟩ := first_zero fr Lf ff _ o rfl (by omega)
    have hm : (0 : Nat) ∉ bsR fr ff z o := fun h => mem_bsR fr ff z _ o rfl h4 0 h rfl
    rw [bsR_cut h1 h2 h3, List.count_append, List.count_cons_self, List.count_eq_zero_of_not_mem hm] at h
    obtain ⟨zs, hl, hs⟩ := seg_of_count fr Lf ff k (z + 1) (by omega)
    exact ⟨z :: zs, by rw [List.length_cons, hl], h1, h2, h3, h4, hs⟩

/-- **Every text of the loop, with nothing assumed of `from`:** it holds k arguments, and the text is the right one if none of them hits the bug; if one does, the text has a NUL in a cell where the right one has a backslash, and both go on behind it. -/
theorem text_cases (fr : Int) (Lf : Nat) (ff : Int → Int) (k : Nat) (S : List Nat) (h : p1Out (bsR fr ff Lf 0) k = some S) :
    ∃ zs, zs.length = k ∧ Seg fr Lf ff 0 zs ∧ (NoBug fr ff 0 zs ∧ S = joinS fr ff 0 zs ∨
      ¬ NoBug fr ff 0 zs ∧ ∃ u x y, S = u ++ 0 :: x ∧ joinS fr ff 0 zs = u ++ 92 :: y ∧ x ≠ [] ∧ y ≠ []) := by
  obtain ⟨zs, hl, hs⟩ := seg_of_count fr Lf ff k 0 (p1Out_count _ _ _ h).1
  subst hl
  refine ⟨zs, rfl, hs, ?_⟩
  by_cases hb : NoBug fr ff 0 zs
  · rw [join_clean fr Lf ff zs 0 hs hb] at h
    exact Or.inl ⟨hb, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, wrong_text fr Lf ff zs 0 S hs hb h⟩

/-! ## 2. The right text, by the cells of the text alone -/

theorem put_get (ua : Int) (P : List Nat) (fu : Int → Int) {i : Nat} (hi : i < P.length) : put ua P fu (ua + (i : Int)) = ((P.getD i 0 : Nat) : Int) := by
  show (if ua ≤ ua + (i : Int) ∧ ua + (i : Int) < ua + (P.length : Int) then ((P.getD (ua + (i : Int) - ua).toNat 0 : Nat) : Int) else fu (ua + (i : Int))) = _
  rw [if_pos ⟨by omega, by omega⟩, show (ua + (i : Int) - ua).toNat = i by omega]

theorem getD_mid (u w : List Nat) (v : Nat) : (u ++ v :: w).getD u.length 0 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

section
variable (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (zs : List Int) (hz : (BitVec.ofInt 64 k).toNat = zs.length) (hne : zs ≠ []) (hseg : Seg fr Lf ff 0 zs)
  (σ : Store) (hσ : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hw : Store.WF σ)
include hz hne hseg hσ hw

/-- **The run returns with the right text in the first cells of `user_args`, WHATEVER IS BEHIND IT, if and only if no argument hits the bug and the text fits.** The left side asks less than `p1_right_iff`'s, so this one says more of the runs that go wrong. -/
theorem p1_right_cells_iff : (∃ a σ' g, Steps₂ (eUnescPackedP1 ua size fr k, σ) (.ret a, σ') ∧ (RegionAt fr Lf ff ∗ RegionAt ua Lu g) σ' ∧
      ∀ i : Nat, i < (joinS fr ff 0 zs).length → g (ua + (i : Int)) = ((((joinS fr ff 0 zs).dropLast ++ [0]).getD i 0 : Nat) : Int)) ↔
    NoBug fr ff 0 zs ∧ (joinS fr ff 0 zs).length ≤ Lu := by
  have hk := k_ne k zs hz hne
  constructor
  · rintro ⟨a, σ', g, hs, hr, hg⟩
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
      have hlt : u.length < (joinS fr ff 0 zs).length := by rw [h2, List.length_append, List.length_cons]; omega
      rw [hg u.length hlt, h2, dropLast_mid u 92 hy, dropLast_mid u 0 hx, put_at, getD_mid] at i
      exact absurd i (by decide)
  · intro h
    obtain ⟨a, σ', hs, hr⟩ := (p1_right_iff ua fr size k Lu Lf fu ff zs hz hne hseg σ hσ hw).2 h
    refine ⟨a, σ', _, hs, hr, fun i hi => put_get ua _ fu ?_⟩
    rw [List.length_append, List.length_dropLast, List.length_singleton]
    omega

end

/-! ## 3. With a frame -/

section
variable (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (hk : (BitVec.ofInt 64 k).toNat ≠ 0)
  (σ σf : Store) (hσ : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hd : Store.Disj σ σf) (hw : Store.WF (σ ⊎ σf))
include hk hσ hd hw

/-- The exact domain, whatever else the store holds. -/
theorem p1_safe_iff_frame : (∀ c, Steps₂ (eUnescPackedP1 ua size fr k, σ ⊎ σf) c → ¬ Faults c) ↔
    ∃ S, p1Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat = some S ∧ S.length ≤ Lu := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨c, h1, h2⟩ := p1_fault (ua := ua) (size := size) (fu := fu) hk hn σ σf hσ hd hw
    exact h c h1 (TF.loadOut_faults h2)
  · rintro ⟨S, hS, hL⟩
    exact (p1_claim (ua := ua) (size := size) (fu := fu) hk hS hL σ σf hσ hd hw).1

/-- The same over the hardened term. -/
theorem p1j_safe_iff_frame (hbyte : UPJX.Bytes fr Lf ff) : (∀ c, Steps₂ (UPJ.eUpj' ua size fr k, σ ⊎ σf) c → ¬ Faults c) ↔
    ∃ S, p1Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat = some S ∧ S.length ≤ Lu := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨c, h1, h2⟩ := UPJX.p1j_fault (ua := ua) (size := size) (fu := fu) hk hbyte hn σ σf hσ hd hw
    exact h c h1 (TF.loadOut_faults h2)
  · rintro ⟨S, hS, hL⟩
    exact (UPJX.p1j_claim (ua := ua) (size := size) (fu := fu) hk hbyte hS hL σ σf hσ hd hw).1

end

/-! ## 4. No empty buffer -/

theorem wf_both {fr ua : Int} {Lf Lu : Nat} {ff fu : Int → Int} {σ : Store} (h : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hw : Store.WF σ) : 0 < Lf ∧ 0 < Lu := by
  have key : ∀ {A : Assn} {p : Int} {n : Nat} {f : Int → Int}, (A ∗ RegionAt p n f) σ → 0 < n := by
    intro A p n f h
    obtain ⟨σ1, σ2, hd, he, -, h2⟩ := h
    have hm : p ∈ σ2.R := by rw [h2.1, Finmap.mem_singleton]
    refine hw.pos p n ?_
    rw [he]
    show (σ1.R ∪ σ2.R).lookup p = _
    rw [Finmap.lookup_union_right (fun h => hd.2 p h hm), h2.1, Finmap.lookup_singleton_eq]
  exact ⟨key (sep_comm h), key h⟩

/-! ## 5. Closed instances of the two "if and only if", on either side -/

section
open Brownfield.SR (pre_of wst byteF)
open Brownfield.SRD (bV1 bV2 bV3 kV1 kV2 kV3 LuV1 LuV3 zsV1 zsV2 zsV3 preV1 segV2)

theorem segV1 : Seg 0 bV1.length (byteF bV1) 0 zsV1 := by
  unfold zsV1
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide, by decide, ?_, trivial⟩
  · intro j h0 h1
    obtain rfl : j = 0 := by omega
    decide
  · intro j h0 h1
    obtain rfl : j = 2 := by omega
    decide

theorem segV3 : Seg 0 bV3.length (byteF bV3) 0 zsV3 := by
  unfold zsV3
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide, by decide, ?_, trivial⟩
  · intro j h0 h1
    obtain rfl : j = 0 := by omega
    decide
  · intro j h0 h1
    obtain rfl : j = 2 := by omega
    decide

theorem preV3 : (RegionAt 0 bV3.length (byteF bV3) ∗ RegionAt bV3.length LuV3 (fun _ => 0)) (wst bV3 LuV3) ∧ Store.WF (wst bV3 LuV3) :=
  pre_of bV3 LuV3 (by decide) (by decide) rfl rfl (by decide) (by decide)

theorem noV3 : NoBug 0 (byteF bV3) 0 zsV3 := ⟨by decide +kernel, by decide +kernel, trivial⟩

/-- `a` NUL `b` NUL, four cells: safe, by `p1_exact_iff`. -/
theorem exact_V3 : ∀ c, Steps₂ (eUnescPackedP1 bV3.length LuV3 0 kV3, wst bV3 LuV3) c → ¬ Faults c :=
  (p1_exact_iff bV3.length 0 LuV3 kV3 LuV3 bV3.length (fun _ => 0) (byteF bV3) zsV3 (by decide) (by decide) segV3 _ preV3.1 preV3.2 (by decide)).2 ⟨noV3, by decide +kernel⟩

/-- `\` NUL `x` NUL, four cells: not safe, by `p1_exact_iff`; the right text would fit. -/
theorem exact_V1 : (¬ ∀ c, Steps₂ (eUnescPackedP1 bV1.length LuV1 0 kV1, wst bV1 LuV1) c → ¬ Faults c) ∧ (joinS 0 (byteF bV1) 0 zsV1).length ≤ LuV1 :=
  ⟨fun h => absurd ((p1_exact_iff bV1.length 0 LuV1 kV1 LuV1 bV1.length (fun _ => 0) (byteF bV1) zsV1 (by decide) (by decide) segV1 _ preV1.1 preV1.2 (by decide)).1 h).1.1 (by decide +kernel),
    by decide +kernel⟩

/-- V2 with ten cells: the run returns (`p1_V2_wrong`), and not with the right text in its first cells, whatever is behind them. -/
theorem right_V2 : ¬ ∃ a σ' g, Steps₂ (eUnescPackedP1 bV2.length 10 0 kV2, wst bV2 10) (.ret a, σ') ∧ (RegionAt 0 bV2.length (byteF bV2) ∗ RegionAt bV2.length 10 g) σ' ∧
    ∀ i : Nat, i < (joinS 0 (byteF bV2) 0 zsV2).length → g ((bV2.length : Int) + (i : Int)) = ((((joinS 0 (byteF bV2) 0 zsV2).dropLast ++ [0]).getD i 0 : Nat) : Int) := fun h =>
  absurd ((p1_right_cells_iff bV2.length 0 10 kV2 10 bV2.length (fun _ => 0) (byteF bV2) zsV2 (by decide) (by decide) segV2 _ preV2w.1 preV2w.2).1 h).1.1 (by decide +kernel)

end

/-! ## 6. The closed call has returned -/

section
open Brownfield.S2BPB Brownfield.S2BXJ Brownfield.LoaderB

/-- At one and the same step the machine is back at its caller with the status word of a normal return, and `user_args` holds 0, 97, 0. -/
theorem bug_returned : ∃ mm, S3.Returned layP S3.stDone (X86.runP PUpj mm cpuP) ∧
    (X86.runP PUpj mm cpuP).mem.readN (cellAddr (scaleLay pU) (BitVec.ofNat 64 0)) 8 = 0 ∧
    (X86.runP PUpj mm cpuP).mem.readN (cellAddr (scaleLay pU) (BitVec.ofNat 64 1)) 8 = 97 ∧
    (X86.runP PUpj mm cpuP).mem.readN (cellAddr (scaleLay pU) (BitVec.ofNat 64 2)) 8 = 0 := by
  obtain ⟨_, mm, _, _, hR, _, h⟩ := p1_bug_at
  simp only [S3.R3] at hR
  exact ⟨mm, hR.1, (h 0 (by decide)).trans (by decide +kernel), (h 1 (by decide)).trans (by decide +kernel), (h 2 (by decide)).trans (by decide +kernel)⟩

end

end Brownfield.R1062

/-! ## 7. At the machine, the cells of `from` (`p1_x86j_any_out` with one conjunct more; its text, spliced) -/

namespace Brownfield.S2BXA
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.S2BX
open Brownfield.SU (put vT bsR)
open Brownfield.SP1 (p1Out)
open Brownfield

theorem p1_x86j_any_out_from (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (S : List Nat)
    (hszR : inRange size = true) (hkR : inRange k = true)
    (hk : (BitVec.ofInt 64 k).toNat ≠ 0) (hS : p1Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat = some S) (hL : S.length ≤ Lu) (hbyte : ∀ j, 0 ≤ j → j < (Lf : Int) → 0 ≤ ff (fr + j) ∧ ff (fr + j) ≤ 255)
    (σ σf : Store) (hP : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hfR : (σ ⊎ σf).R.lookup fr = some Lf) (huR : (σ ⊎ σf).R.lookup ua = some Lu)
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {p : X86.Program} {Ly : S3.Lay3}
    (hCdef : C = S3.ctxOfU ilen (lower2T Γpj (eTyUpj size k) []).2 (lower2T Γpj (eTyUpj size k) []).1 base)
    (hp : p = S3.lower3u ilen (lower2T Γpj (eTyUpj size k) []).2 (lower2T Γpj (eTyUpj size k) []).1 base) (hC : ∀ o, 1 ≤ ilen o)
    (hbytes : S3.bytes C (S3.allCode C (lower2T Γpj (eTyUpj size k) []).2 (lower2T Γpj (eTyUpj size k) []).1) < 2 ^ 64)
    (hNm : S3.needW (lower2T Γpj (eTyUpj size k) []).1 ≤ Ly.bufN)
    (hNt : ∀ x ∈ (lower2T Γpj (eTyUpj size k) []).2, S3.needW x.2 ≤ Ly.bufN)
    (hLy : Ly.Ok) (hcanon : ∀ a i, p.at? a = some i → X86.canonical a = true) (hretc : X86.canonical Ly.ret0 = true)
    (hstub : Ly.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {cpu : X86.Cpu}
    (hD : S3.DriverCall Ly [scaleLay fr, BitVec.ofNat 64 Lf, scaleLay ua, BitVec.ofNat 64 Lu] (scaleMem (σ ⊎ σf)) cpu)
    (hrip : cpu.rip = base) (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → Ly.live a) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyUpj size k), σ ⊎ σf) (.ret a, σ') → Atom.eval a = some w →
      ∃ mm, (∃ ws m', S3.R3 C p Ly (.done ws, m') (X86.runP p mm cpu) ∧
          VIRC.B.VRel (lower2T Γpj (eTyUpj size k) []).2 scaleLay σ' upjTr (valOf vT) ws ∧
          (∀ i : Nat, i < Lu → (X86.runP p mm cpu).mem.readN (cellAddr (scaleLay ua) (BitVec.ofNat 64 i)) 8 =
            BitVec.ofInt 64 ((put ua (S.dropLast ++ [0]) fu) (ua + (i : Int)))) ∧
          (∀ i : Nat, i < Lf → (X86.runP p mm cpu).mem.readN (cellAddr (scaleLay fr) (BitVec.ofNat 64 i)) 8 = BitVec.ofInt 64 (ff (fr + (i : Int))))) ∨
        (∃ j Wr, WN (lower2T Γpj (eTyUpj size k) []).2 j
            (.run (lower2T Γpj (eTyUpj size k) []).1 [scaleLay fr, BitVec.ofNat 64 Lf, scaleLay ua, BitVec.ofNat 64 Lu] [],
              scaleMem (σ ⊎ σf)) Wr ∧ S3.ResWhy Ly Wr.1 ∧ S3.ResExit Ly (X86.runP p mm cpu)) := by
  intro a σ' w hs hwv
  obtain ⟨mm, h⟩ := S3.B.G.compile_x86_mem Γpj [true, true] (eTyUpj size k) upjTr [.const (.cap fr), .const (.cap ua)] _
    (upj_typedB size k) (upj_wfB size k) (upj_fnOk size k) (upj_ok2 size k hszR hkR) (upj_hlen fr ua) (upj_good fr ua)
    (upj_hT size k) (envRel_cap2 hfR huR) (loader_ok hw hpl hcl).1 (loader_ok hw hpl hcl).2
    hCdef hp hC hbytes hNm hNt hLy hcanon hretc hstub hD hrip hlive
    (p1_noFault_any ua fr size k Lu Lf fu ff S hk hS hL hbyte σ σf hP hd hw)
    (upj_srcInRange_typed size k fr ua Lf (σ ⊎ σf) hfR (by have := hpl fr Lf hfR; omega)) a σ' w hs hwv
  obtain ⟨hval, σq, -, hσ', hQ⟩ :=
    p1_typed_any ua fr size k Lu Lf fu ff S hk hS hL hbyte σ σf hP hd hw a w σ' hs hwv
  rw [hval] at h
  rcases h with ⟨ws, m', hR, hv, -, hm', hRR⟩ | hres
  · refine ⟨mm, .inl ⟨ws, m', hR, hv, fun i hi => ?_, fun i hi => ?_⟩⟩
    · obtain ⟨hRq, hHq⟩ := S3.B.G.regionAt_right_cell (σf := σf) hQ hi
      rw [← hσ'] at hRq hHq
      exact S3.B.G.readback_cell hR hm' hRR hlive hRq hi hHq
    · obtain ⟨hRq, hHq⟩ := S3.B.G.regionAt_right_cell (σf := σf) (sep_comm hQ) hi
      rw [← hσ'] at hRq hHq
      exact S3.B.G.readback_cell hR hm' hRR hlive hRq hi hHq
  · exact ⟨mm, .inr hres⟩

end Brownfield.S2BXA

#print axioms Brownfield.R1062.text_cases
#print axioms Brownfield.R1062.p1_right_cells_iff
#print axioms Brownfield.R1062.p1_safe_iff_frame
#print axioms Brownfield.R1062.p1j_safe_iff_frame
#print axioms Brownfield.R1062.wf_both
#print axioms Brownfield.R1062.exact_V3
#print axioms Brownfield.R1062.exact_V1
#print axioms Brownfield.R1062.right_V2
#print axioms Brownfield.R1062.bug_returned
#print axioms Brownfield.S2BXA.p1_x86j_any_out_from
