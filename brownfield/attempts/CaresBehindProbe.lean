/-
  row 1094 (PREDICTIONS-CARES-BEHIND, BH5). Nothing imports this file.
  - `old_from_new`: `wvc_fault_full`'s statement, its text put in by a script, from `wvc_fault_any`: so what was asked of the name's place is not needed.
  - `behind`: a store that is written down. A buffer of two cells at 1000 holds 7 and 7, and the name `\.` with its NUL is in the three cells from 1002, right behind it. The old premise is false there (`not_hap`). A run faults, the buffer holds 1 and 46, and the name is what it was.
  Predicted: `saltbuild EXIT=0`, all on propext, Classical.choice and Quot.sound at most.
-/
import Brownfield.S2B.CaresBehind

namespace Brownfield.R1094
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.S2BX
open Brownfield.SL (NoZ)
open Brownfield.SU (bsR bsN byt put)
open Brownfield.CS (enc)
open Brownfield.CP (labsLt)
open Brownfield
open Brownfield.S2BXE (Held frameR frameH)
open Brownfield.SMR (afV)
open Brownfield.CFT (left_H right_R right_H)
open Brownfield.STU (Apart lookupU lookupUH lookupR_left region_inv region_lookup wf_union disj_of_apart sep_union wf_region apart_region)
open Brownfield.WS (regSt regSt_at)
open Brownfield.S2BXN (wv_name_kept)
open Brownfield.S2BXF (two_inv wv_fault_full wv_af_open)
open Brownfield.REN (renC renT renV Twin Sep Out Same fault_renamed)

open Brownfield.S2BXR

theorem old_from_new (q0 name z : Int) (Lq Ln : Nat) (fq fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) (hzero : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hlab : labsLt (2 ^ 31) (bsR name fn z 0)) (hlong : (Lq : Int) < ((enc (bsR name fn z 0)).1.length : Int))
    (hap : name + (Ln : Int) ≤ q0 ∨ q0 + ((enc (bsR name fn z 0)).1.length : Int) ≤ name)
    (σ σf : Store) (hP : (RegionAt name Ln fn ∗ RegionAt q0 Lq fq) σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hnR : (σ ⊎ σf).R.lookup name = some Ln) (hqR : (σ ⊎ σf).R.lookup q0 = some Lq)
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {p : X86.Program} {Ly : S3.Lay3}
    (hCdef : C = S3.ctxOf ilen (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1 base)
    (hp : p = S3.lower3 ilen (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1 base) (hC : ∀ o, 1 ≤ ilen o)
    (hbytes : S3.bytes C (S3.allCode C (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1) < 2 ^ 64)
    (hNm : S3.needW (lower2T Γw eTyW []).1 ≤ Ly.bufN)
    (hNt : ∀ x ∈ (lower2T Γw eTyW []).2, S3.needW x.2 ≤ Ly.bufN)
    (hLy : Ly.Ok) (hcanon : ∀ a i, p.at? a = some i → X86.canonical a = true) (hretc : X86.canonical Ly.ret0 = true)
    (hstub : Ly.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {cpu : X86.Cpu}
    (hD : S3.DriverCall Ly [scaleLay name, BitVec.ofNat 64 Ln, scaleLay q0, BitVec.ofNat 64 Lq] (scaleMem (σ ⊎ σf)) cpu)
    (hrip : cpu.rip = base) (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → Ly.live a)
    (hEnv : 8 * 46 ≤ Ly.env0.toNat - Ly.envLo.toNat) (hStk : 16 * (1 + 2) + 8 ≤ Ly.rsp0.toNat + 8 - Ly.stkLo.toNat) :
    ∃ mm, ∃ m', S3.R3 C p Ly (.fault, m') (X86.runP p mm cpu) ∧ Held σf (X86.runP p mm cpu).mem ∧
      (∀ i : Nat, i < Ln → (X86.runP p mm cpu).mem.readN (cellAddr (scaleLay name) (BitVec.ofNat 64 i)) 8 = BitVec.ofInt 64 (fn (name + (i : Int)))) ∧
      ∀ i : Nat, i < Lq → (X86.runP p mm cpu).mem.readN (cellAddr (scaleLay q0) (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((enc (bsR name fn z 0)).1.getD i 0) :=
  wvc_fault_any q0 name z Lq Ln fq fn hz0 hzL hzero hnz hlab hlong σ σf hP hd hw hpl hcl hnR hqR hCdef hp hC hbytes hNm hNt hLy hcanon hretc hstub hD hrip hlive hEnv hStk

/-- `\.` and its NUL, from the cell 1002. -/
def fnB (a : Int) : Int := if a = 1002 then 92 else if a = 1003 then 46 else 0

theorem nameB : bsR 1002 fnB 2 0 = [92, 46] := by decide

/-- The old premise, for the name at 1002 and the buffer at 1000. -/
theorem not_hap : ¬ ((1002 : Int) + ((3 : Nat) : Int) ≤ 1000 ∨ (1000 : Int) + ((enc (bsR 1002 fnB 2 0)).1.length : Int) ≤ 1002) := by
  rw [nameB, Brownfield.S2BRanE.encDot]
  decide

theorem behind : ∃ S, Steps₂ (instL 0 [.const (.cap 1002), .const (.cap 1000)] eTyW, (regSt 1002 3 fnB ⊎ regSt 1000 2 fun _ => 7) ⊎ Store.empty) S ∧ Faults S ∧
    S.2.H.lookup 1000 = some 1 ∧ S.2.H.lookup 1001 = some 46 ∧ S.2.H.lookup 1002 = some 92 ∧ S.2.H.lookup 1003 = some 46 ∧ S.2.H.lookup 1004 = some 0 := by
  have a1 := regSt_at 1002 3 fnB
  have a2 := regSt_at 1000 2 fun _ => 7
  have w1 := wf_region (by decide) a1
  have w2 := wf_region (by decide) a2
  have ap : Apart (regSt 1002 3 fnB) (regSt 1000 2 fun _ => 7) := apart_region a1 a2 (Or.inr (by decide))
  have hP : (RegionAt 1002 3 fnB ∗ RegionAt 1000 2 fun _ => 7) (regSt 1002 3 fnB ⊎ regSt 1000 2 fun _ => 7) := sep_union (disj_of_apart w1 w2 ap) a1 a2
  have w := wf_union w1 w2 ap
  have hw : Store.WF ((regSt 1002 3 fnB ⊎ regSt 1000 2 fun _ => 7) ⊎ Store.empty) := by
    rw [Brownfield.STU.union_empty]
    exact w
  have hen : (enc (bsR 1002 fnB 2 0)).1 = [1, 46, 0] := by
    rw [nameB, Brownfield.S2BRanE.encDot]
  obtain ⟨S, hS, hF, hR, hH, hq⟩ := wv_fault_any 1000 1002 2 2 3 (fun _ => 7) fnB (by decide) (by decide) (by decide)
    (fun j h0 h1 => by
      have hj : j = 0 ∨ j = 1 := by omega
      rcases hj with rfl | rfl <;> decide)
    (by rw [nameB]; exact Brownfield.S2BRanE.labs_short (2 ^ 31) 2 _ (by decide) (by decide)) (by rw [hen]; decide) _ Store.empty hP (Brownfield.STU.disj_empty _) hw
  have hk := (wv_name_kept 1000 1002 3 (by decide) hw (lookupR_left (right_R (sep_comm hP))) S hS).2
  have cell : ∀ i : Nat, i < 3 → S.2.H.lookup (1002 + (i : Int)) = some (fnB (1002 + (i : Int))) := fun i hi =>
    (hk i hi).trans (left_H (right_H (sep_comm hP) ⟨by omega, by omega⟩))
  have b0 := hq 0 (by decide)
  have b1 := hq 1 (by decide)
  rw [hen] at b0 b1
  exact ⟨S, hS, hF, b0, b1, (cell 0 (by decide)).trans (by decide), (cell 1 (by decide)).trans (by decide), (cell 2 (by decide)).trans (by decide)⟩

end Brownfield.R1094

#print axioms Brownfield.R1094.old_from_new
#print axioms Brownfield.R1094.not_hap
#print axioms Brownfield.R1094.behind
