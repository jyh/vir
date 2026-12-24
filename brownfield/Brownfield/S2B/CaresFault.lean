/-
  row 1082, object 2 (PREDICTIONS-CARES-FAULT): THE NAME WRITER OF c-ares 1.11.0 (CVE-2016-5180, repaired in 2016) IS SAFE IF AND ONLY IF ITS BYTES FIT. `out` is what the specification `enc` writes for the name.
  - Part 1: two buffers, and the same two with the second one enlarged to |out| cells (`two_rooms`). Names no program.
  - Part 2: `wv_fault_small`: `out` longer than the buffer: a run that faults exists, and it leaves the caller's other cells as they were. `wv_safe_iff`: no run faults if and only if `out` is no longer than the buffer.
  - Part 3: the name `\.` in a buffer of any size, `dot_iff`, and in the two cells that 1.11.0 allots, `dot_faults`.
  No block of the writer is looked at. The enlarged buffer holds, behind the real one, a value that the writer will change; the run there returns and has changed it (`wv_typed_halts_tight`, `wv_value_typed_tight`), so the run in the real buffer is refused an access (SmallRoomAF.lean).
  What it does NOT say: which access is refused. And the enlarged buffer has to have a place: the name may not lie in the first |out| cells from the buffer's start (`hap`).
-/
import Brownfield.SmallRoomAF
import Brownfield.WrapStore
import Brownfield.S2B.StoreUnion
import Brownfield.S2B.TotalEv
import Brownfield.GreenCaresItem5

namespace Brownfield.CFT
open VIRC VIRL1 VIRL2
open Brownfield.S2BS Brownfield.SMR
open Brownfield.STU (Apart lookupU lookupR_left wf_union disj_of_apart sep_union region_inv wf_region apart_region)
open Brownfield.WS (regSt regSt_at)
open Brownfield.SL (NoZ)
open Brownfield.SU (bsR put)
open Brownfield.CS (enc lab)
open Brownfield.CP (labsLt labsC)
open Brownfield.SR (byteF)
open Brownfield.CR (bC zC)

/-! ## 1. Two buffers, and the second one enlarged -/

theorem left_H {σ₁ σ₂ : Store} {a v : Int} (h : σ₁.H.lookup a = some v) : (σ₁ ⊎ σ₂).H.lookup a = some v := by
  show (σ₁.H ∪ σ₂.H).lookup a = _
  rw [Finmap.lookup_union_left (Finmap.mem_iff.2 ⟨v, h⟩)]
  exact h

theorem right_R {P : Assn} {b : Int} {n : Nat} {f : Int → Int} {σ : Store} (hP : (P ∗ RegionAt b n f) σ) : σ.R.lookup b = some n := by
  obtain ⟨σ1, σ2, ⟨-, hdR⟩, rfl, -, h2⟩ := hP
  have hm : b ∈ σ2.R := by rw [h2.1, Finmap.mem_singleton]
  show (σ1.R ∪ σ2.R).lookup b = some n
  rw [Finmap.lookup_union_right (fun h => hdR b h hm), h2.1, Finmap.lookup_singleton_eq]

theorem right_H {P : Assn} {b : Int} {n : Nat} {f : Int → Int} {σ : Store} (hP : (P ∗ RegionAt b n f) σ) {a : Int} (ha : Store.InRegion a b n) :
    σ.H.lookup a = some (f a) := by
  obtain ⟨σ1, σ2, ⟨hdH, -⟩, rfl, -, h2⟩ := hP
  have hl : σ2.H.lookup a = some (f a) := by rw [h2.2, if_pos ha]
  have hm : a ∈ σ2.H := Finmap.mem_iff.2 ⟨_, hl⟩
  show (σ1.H ∪ σ2.H).lookup a = some (f a)
  rw [Finmap.lookup_union_right (fun h => hdH a h hm), hl]

/-- **The enlarged buffer.** σ holds the name and a buffer of Lq cells, and `out` is longer than that. There is a store τ that holds the same name and a buffer of |out| cells at the same place, equal to the first on its Lq cells; σ, with anything beside it, lies under τ; and to write `out` into τ's buffer changes the cell behind the Lq. -/
theorem two_rooms {name q0 : Int} {Ln Lq : Nat} {fn fq : Int → Int} {out : List Nat} (hLn : 0 < Ln) (hlong : Lq < out.length)
    (hap : name + (Ln : Int) ≤ q0 ∨ q0 + (out.length : Int) ≤ name) {σ : Store} (σf : Store)
    (hP : (RegionAt name Ln fn ∗ RegionAt q0 Lq fq) σ) :
    ∃ (g : Int → Int) (τ : Store), τ.WF ∧ (RegionAt name Ln fn ∗ RegionAt q0 out.length g) τ ∧ Under (σ ⊎ σf) τ ∧
      (∀ b, ¬ Store.InRegion b name Ln → ¬ Store.InRegion b q0 Lq → Beyond (σ ⊎ σf) τ b) ∧
      ∀ τ', (RegionAt name Ln fn ∗ RegionAt q0 out.length (put q0 out g)) τ' → τ'.H.lookup (q0 + (Lq : Int)) ≠ τ.H.lookup (q0 + (Lq : Int)) := by
  obtain ⟨g, hg⟩ : ∃ g : Int → Int, g = fun a => if a < q0 + (Lq : Int) then fq a else put q0 out (fun _ => 0) a + 1 := ⟨_, rfl⟩
  have hgl : ∀ a, a < q0 + (Lq : Int) → g a = fq a := fun a h => by rw [hg]; exact if_pos h
  have hgr : ∀ a, ¬ a < q0 + (Lq : Int) → g a = put q0 out (fun _ => 0) a + 1 := fun a h => by rw [hg]; exact if_neg h
  have hN : 0 < out.length := by omega
  have h1 := regSt_at name Ln fn
  have h2 := regSt_at q0 out.length g
  have w1 := wf_region hLn h1
  have w2 := wf_region hN h2
  have hap' : Apart (regSt name Ln fn) (regSt q0 out.length g) := apart_region h1 h2 hap
  have hPτ : (RegionAt name Ln fn ∗ RegionAt q0 out.length g) (regSt name Ln fn ⊎ regSt q0 out.length g) := sep_union (disj_of_apart w1 w2 hap') h1 h2
  have hinv : ∀ (p : Int) (n' : Nat), (regSt name Ln fn ⊎ regSt q0 out.length g).R.lookup p = some n' → p = name ∨ p = q0 := by
    intro p n' h
    rcases lookupU h with h | h
    · exact Or.inl (region_inv h1 h).1
    · exact Or.inr (region_inv h2 h).1
  have rn : (σ ⊎ σf).R.lookup name = some Ln := lookupR_left (right_R (sep_comm hP))
  have rq : (σ ⊎ σf).R.lookup q0 = some Lq := lookupR_left (right_R hP)
  refine ⟨g, _, wf_union w1 w2 hap', hPτ, ?_, ?_, ?_⟩
  · intro p n' hp
    rcases hinv p n' hp with e | e
    · rw [e]
      refine ⟨Ln, rn, fun i h0 hi => ?_⟩
      have hin : Store.InRegion (name + i) name Ln := ⟨by omega, by omega⟩
      exact ⟨fn (name + i), left_H (right_H (sep_comm hP) hin), right_H (sep_comm hPτ) hin⟩
    · rw [e]
      refine ⟨Lq, rq, fun i h0 hi => ?_⟩
      have hin : Store.InRegion (q0 + i) q0 Lq := ⟨by omega, by omega⟩
      have hin' : Store.InRegion (q0 + i) q0 out.length := ⟨by omega, by omega⟩
      exact ⟨fq (q0 + i), left_H (right_H hP hin), (right_H hPτ hin').trans (congrArg some (hgl (q0 + i) (by omega)))⟩
  · intro b hbn hbq p n' n hp hn
    rcases hinv p n' hp with e | e
    · rw [e] at hn ⊢
      have en : n = Ln := Option.some.inj (hn.symm.trans rn)
      rw [en]
      exact hbn
    · rw [e] at hn ⊢
      have en : n = Lq := Option.some.inj (hn.symm.trans rq)
      rw [en]
      exact hbq
  · intro τ' hτ' he
    have hx : Store.InRegion (q0 + (Lq : Int)) q0 out.length := ⟨by omega, by omega⟩
    have e1 := right_H hτ' hx
    have e2 := right_H hPτ hx
    have hput : ∀ f : Int → Int, put q0 out f (q0 + (Lq : Int)) = ((out.getD (q0 + (Lq : Int) - q0).toNat 0 : Nat) : Int) := fun f =>
      if_pos (show q0 ≤ q0 + (Lq : Int) ∧ q0 + (Lq : Int) < q0 + (out.length : Int) from ⟨by omega, by omega⟩)
    have e3 := Option.some.inj (e1.symm.trans (he.trans e2))
    rw [hgr (q0 + (Lq : Int)) (by omega), hput, hput] at e3
    omega

/-! ## 2. The writer -/

set_option maxRecDepth 200000 in
/-- The writer's code names no `alloc` and no `free`. -/
theorem wv_af (name q0 : Int) : afT (lowerT (instL 0 [.const (.cap name), .const (.cap q0)] eTyW)) = true := rfl

/-- **The buffer is too short: the writer faults.** σ holds the name, a C string with labels shorter than 2^31 bytes, and a buffer of Lq cells with any contents; `out` is longer than Lq; the name does not lie in the first |out| cells from the buffer's start. Then, whatever σf holds beside them, a run of the writer faults, with the regions as they were and every cell outside of the two buffers as it was. -/
theorem wv_fault_small (q0 name z : Int) (Lq Ln : Nat) (fq fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) (hzero : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hlab : labsLt (2 ^ 31) (bsR name fn z 0)) (hlong : (Lq : Int) < ((enc (bsR name fn z 0)).1.length : Int))
    (hap : name + (Ln : Int) ≤ q0 ∨ q0 + ((enc (bsR name fn z 0)).1.length : Int) ≤ name)
    (σ σf : Store) (hP : (RegionAt name Ln fn ∗ RegionAt q0 Lq fq) σ) :
    ∃ S, Steps₂ (instL 0 [.const (.cap name), .const (.cap q0)] eTyW, σ ⊎ σf) S ∧ Faults S ∧ S.2.R = (σ ⊎ σf).R ∧
      ∀ b, ¬ Store.InRegion b name Ln → ¬ Store.InRegion b q0 Lq → S.2.H.lookup b = (σ ⊎ σf).H.lookup b := by
  have hLn : 0 < Ln := by omega
  have hlong' : Lq < (enc (bsR name fn z 0)).1.length := by omega
  obtain ⟨g, τ, hwτ, hPτ, hu, hB, hne⟩ := two_rooms hLn hlong' hap σf hP
  have hwτ' : Store.WF (τ ⊎ Store.empty) := by
    rw [STU.union_empty]
    exact hwτ
  obtain ⟨a, w, τ', hs, hwv⟩ := wv_typed_halts_tight q0 name z (enc (bsR name fn z 0)).1.length Ln g fn hz0 hzL hzero hnz hlab (Int.le_refl _)
    τ Store.empty hPτ (STU.disj_empty τ) hwτ'
  obtain ⟨-, σq, -, hσ', hQ⟩ := wv_value_typed_tight q0 name z (enc (bsR name fn z 0)).1.length Ln g fn hz0 hzL hzero hnz hlab (Int.le_refl _)
    τ Store.empty hPτ (STU.disj_empty τ) hwτ' a w τ' hs hwv
  rw [STU.union_empty] at hs hσ'
  rw [hσ'] at hs
  have hxn : ¬ Store.InRegion (q0 + (Lq : Int)) name Ln := by
    unfold Store.InRegion
    omega
  have hxq : ¬ Store.InRegion (q0 + (Lq : Int)) q0 Lq := by
    unfold Store.InRegion
    omega
  obtain ⟨S, hS, hF, hR, hH⟩ := small_faults_closed (wv_frag_typed name q0) (wv_af name q0) hu hs hwv (hB _ hxn hxq) (hne σq hQ)
  exact ⟨S, hS, hF, hR, fun b h1 h2 => hH b (hB b h1 h2)⟩

/-- **The writer is safe if and only if its bytes fit.** -/
theorem wv_safe_iff (q0 name z : Int) (Lq Ln : Nat) (fq fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) (hzero : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hlab : labsLt (2 ^ 31) (bsR name fn z 0))
    (hap : name + (Ln : Int) ≤ q0 ∨ q0 + ((enc (bsR name fn z 0)).1.length : Int) ≤ name)
    (σ σf : Store) (hP : (RegionAt name Ln fn ∗ RegionAt q0 Lq fq) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf)) :
    (∀ S, Steps₂ (instL 0 [.const (.cap name), .const (.cap q0)] eTyW, σ ⊎ σf) S → ¬ Faults S) ↔
      ((enc (bsR name fn z 0)).1.length : Int) ≤ (Lq : Int) := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨S, hS, hF, -⟩ := wv_fault_small q0 name z Lq Ln fq fn hz0 hzL hzero hnz hlab (by omega) hap σ σf hP
    exact h S hS hF
  · intro h
    obtain ⟨hsafe, -⟩ := Brownfield.S2BX.wv_noFaultPVT q0 name z Lq Ln fq fn hz0 hzL hzero hnz hlab h σ σf hP hd hwf
    exact hsafe

/-! ## 3. The name `\.` -/

/-- The writer writes three bytes for `\.`: 1, the dot, 0. -/
theorem outC : (enc (bsR 0 (byteF bC) zC 0)).1.length = 3 := by
  have h : bsR 0 (byteF bC) zC 0 = [92, 46] := by decide
  have he : enc [92, 46] = ([1, 46, 0], true) := by simp [enc, Brownfield.CS.encW, lab]
  exact (congrArg (fun l => (enc l).1.length) h).trans (congrArg (fun q : List Nat × Bool => q.1.length) he)

/-- `\.` with its NUL at 0, and a buffer of r cells at 16. -/
def σDot (r : Nat) : Store := regSt 0 3 (byteF bC) ⊎ regSt 16 r (fun _ => 0)

theorem dotNoZ : NoZ 0 (byteF bC) zC := by
  intro j h0 h2
  have hj : j = 0 ∨ j = 1 := by
    have : zC = 2 := rfl
    omega
  rcases hj with rfl | rfl <;> decide

/-- **For the name `\.`, any buffer:** no run faults if and only if it has three cells or more. No premise but that there is a buffer. -/
theorem dot_iff (r : Nat) (hr : 0 < r) :
    (∀ S, Steps₂ (instL 0 [.const (.cap 0), .const (.cap 16)] eTyW, σDot r) S → ¬ Faults S) ↔ 3 ≤ r := by
  have h1 := regSt_at 0 3 (byteF bC)
  have h2 := regSt_at 16 r (fun _ => 0)
  have hap : (0 : Int) + ((3 : Nat) : Int) ≤ 16 := by decide
  have ha : Apart (regSt 0 3 (byteF bC)) (regSt 16 r fun _ => 0) := apart_region h1 h2 (Or.inl hap)
  have w1 := wf_region (by decide) h1
  have w2 := wf_region hr h2
  have hP : (RegionAt 0 3 (byteF bC) ∗ RegionAt 16 r fun _ => 0) (σDot r) := sep_union (disj_of_apart w1 w2 ha) h1 h2
  have hw : Store.WF (σDot r ⊎ Store.empty) := by
    rw [STU.union_empty]
    exact wf_union w1 w2 ha
  have h := wv_safe_iff 16 0 zC r 3 (fun _ => 0) (byteF bC) (by decide) (by decide) (by decide) dotNoZ labsC (Or.inl hap) (σDot r) Store.empty hP
    (STU.disj_empty _) hw
  rw [STU.union_empty, outC] at h
  exact h.trans ⟨fun h => by omega, fun h => by omega⟩

/-- **The call of the CVE's own example:** c-ares 1.11.0 allots two cells for `\.` (`LqC`), one too few, and a run of the writer faults. -/
theorem dot_faults : ∃ S, Steps₂ (instL 0 [.const (.cap 0), .const (.cap 16)] eTyW, σDot Brownfield.CR.LqC) S ∧ Faults S := by
  by_contra hc
  have h := (dot_iff Brownfield.CR.LqC (by decide)).1 fun S hS hF => hc ⟨S, hS, hF⟩
  exact absurd h (by decide)

end Brownfield.CFT

#print axioms Brownfield.CFT.two_rooms
#print axioms Brownfield.CFT.wv_af
#print axioms Brownfield.CFT.wv_fault_small
#print axioms Brownfield.CFT.wv_safe_iff
#print axioms Brownfield.CFT.dot_iff
#print axioms Brownfield.CFT.dot_faults
