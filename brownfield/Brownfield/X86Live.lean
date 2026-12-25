/-
  STATUS-vir row 520, first act (evidence's F2 on RESULTS-TYPED-PROBE-B): `hlive` is vacuous on the empty store. `VIRBridge.Live σ lay a`
  needs `σ.R.lookup p = some n`, which is false on `Store.empty`, the same vacuity as `layout_empty`. So both x86 theorems hold
  without it: `u32_add_x86_proved'` and `land_x86_proved'` keep exactly the other target-side premises.
-/
import Brownfield.TypedLand

namespace Brownfield
open VIRC VIRL1 VIRL2

set_option autoImplicit false

theorem live_empty (lay : Int → W) (a : W) : ¬ VIRBridge.Live Store.empty lay a := by
  rintro ⟨p, n, i, h, -, -⟩
  simp [Store.empty] at h

/-- `u32_add_x86_proved` with `hlive` discharged. -/
theorem u32_add_x86_proved' (a : Int) (ha : inRange a = true) {lay : Int → W} {m : WMem}
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {P : X86.Program} {L : S3.Lay3}
    (hCdef : C = S3.ctxOfU ilen (lower2T [] (eU a) []).2 (lower2T [] (eU a) []).1 base)
    (hP : P = S3.lower3u ilen (lower2T [] (eU a) []).2 (lower2T [] (eU a) []).1 base) (hC : ∀ o, 1 ≤ ilen o)
    (hb : S3.bytes C (S3.allCode C (lower2T [] (eU a) []).2 (lower2T [] (eU a) []).1) < 2 ^ 64)
    (hNm : S3.needW (lower2T [] (eU a) []).1 ≤ L.bufN) (hNt : ∀ x ∈ (lower2T [] (eU a) []).2, S3.needW x.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, P.at? a = some i → X86.canonical a = true) (hretc : X86.canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {s : X86.Cpu} (hD : S3.DriverCall L [] m s) (hrip : s.rip = base)
    {aR : Atom₂} {σ' : Store} {w : Atom₂}
    (hs : Steps₂ (eU a, Store.empty) (.ret aR, σ')) (hev : Atom.eval aR = some w) :
    w = .const (.bits .w32 (BitVec.ofInt 32 a + 1 : BitVec 32)) ∧ ∃ mm,
      (∃ W', S3.R3 C P L W' (X86.runP P mm s) ∧
        ((∃ ws m', W' = (.done ws, m') ∧ VRel (lower2T [] (eU a) []).2 lay σ' b32T (valOf w) ws) ∨ W'.1 = .ovf)) ∨
      (∃ j Wr, WN (lower2T [] (eU a) []).2 j (.run (lower2T [] (eU a) []).1 [] [], m) Wr ∧
        S3.ResWhy L Wr.1 ∧ S3.ResExit L (X86.runP P mm s)) :=
  u32_add_x86_proved a ha hCdef hP hC hb hNm hNt hL hcanon hretc hstub hD hrip
    (fun x hx => absurd hx (live_empty lay x)) hs hev

/-- `land_x86_proved` with `hlive` discharged. -/
theorem land_x86_proved' (a b : Int) (ha1 : -2147483648 ≤ a) (ha2 : a < 2147483648) (hb1 : -2147483648 ≤ b)
    (hb2 : b < 2147483648) {lay : Int → W} {m : WMem}
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {P : X86.Program} {L : S3.Lay3}
    (hCdef : C = S3.ctxOfU ilen (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1 base)
    (hP : P = S3.lower3u ilen (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1 base) (hC : ∀ o, 1 ≤ ilen o)
    (hb : S3.bytes C (S3.allCode C (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1) < 2 ^ 64)
    (hNm : S3.needW (lower2T [] (eL a b) []).1 ≤ L.bufN) (hNt : ∀ x ∈ (lower2T [] (eL a b) []).2, S3.needW x.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, P.at? a = some i → X86.canonical a = true) (hretc : X86.canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {s : X86.Cpu} (hD : S3.DriverCall L [] m s) (hrip : s.rip = base)
    {aR : Atom₂} {σ' : Store} {w : Atom₂}
    (hs : Steps₂ (eL a b, Store.empty) (.ret aR, σ')) (hev : Atom.eval aR = some w) :
    w = .const (.bits .w32 (BitVec.ofNat Width.w32.n (if 0 < a ∧ 0 < b then 1 else 0))) ∧ ∃ mm,
      (∃ W', S3.R3 C P L W' (X86.runP P mm s) ∧
        ((∃ ws m', W' = (.done ws, m') ∧ VRel (lower2T [] (eL a b) []).2 lay σ' b32T (valOf w) ws) ∨ W'.1 = .ovf)) ∨
      (∃ j Wr, WN (lower2T [] (eL a b) []).2 j (.run (lower2T [] (eL a b) []).1 [] [], m) Wr ∧
        S3.ResWhy L Wr.1 ∧ S3.ResExit L (X86.runP P mm s)) :=
  land_x86_proved a b ha1 ha2 hb1 hb2 hCdef hP hC hb hNm hNt hL hcanon hretc hstub hD hrip
    (fun x hx => absurd hx (live_empty lay x)) hs hev

end Brownfield

#check @Brownfield.live_empty
#print axioms Brownfield.live_empty
#print axioms Brownfield.u32_add_x86_proved'
#print axioms Brownfield.land_x86_proved'
