/- STATUS-vir row 521, step 3c (PREDICTIONS-TARGET-B5): the free-a byte count by REDUCTION (`conv_lhs => reduce`, the engine
   `#reduce` used at bf-071), then the every-a theorem on it. Not part of the library until it is green. Declared before its
   build: no error. -/
import Brownfield.X86Concrete

namespace Brownfield
open VIRC VIRL1 VIRL2

set_option autoImplicit false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytes_u_red (a : Int) :
    S3.bytes (Cu a) (S3.allCode (Cu a) (lower2T [] (eU a) []).2 (lower2T [] (eU a) []).1) = 1274 := by
  with_unfolding_all conv_lhs => reduce

/-- **u32_add_x86_concrete.** For every a in range: `u32_add_x86_proved'` on `layU`, ilen15 and base0, keeping only the caller's
state and the source run. -/
theorem u32_add_x86_concrete (a : Int) (ha : inRange a = true) {lay : Int → W} {m : WMem} {s : X86.Cpu}
    (hD : S3.DriverCall layU [] m s) (hrip : s.rip = base0)
    {aR : Atom₂} {σ' : Store} {w : Atom₂}
    (hs : Steps₂ (eU a, Store.empty) (.ret aR, σ')) (hev : Atom.eval aR = some w) :
    w = .const (.bits .w32 (BitVec.ofInt 32 a + 1 : BitVec 32)) ∧ ∃ mm,
      (∃ W', S3.R3 (Cu a) (Pu a) layU W' (X86.runP (Pu a) mm s) ∧
        ((∃ ws m', W' = (.done ws, m') ∧ VRel (lower2T [] (eU a) []).2 lay σ' b32T (valOf w) ws) ∨ W'.1 = .ovf)) ∨
      (∃ j Wr, WN (lower2T [] (eU a) []).2 j (.run (lower2T [] (eU a) []).1 [] [], m) Wr ∧
        S3.ResWhy layU Wr.1 ∧ S3.ResExit layU (X86.runP (Pu a) mm s)) :=
  u32_add_x86_proved' a ha (lay := lay) (m := m) (ilen := ilen15) (base := base0) (C := Cu a) (P := Pu a)
    (L := layU) rfl rfl (fun _ => (by decide : 1 ≤ 15)) (by rw [bytes_u_red]; decide) (by rw [needMain_u]; decide)
    (fun x hx => of_decide_eq_true (List.all_eq_true.mp (needTbl_u a) x hx)) layU_ok (hcanon_u a (bytes_u_red a)) retc
    (by rw [stubBytes_u]; decide) hD hrip hs hev

end Brownfield

#check @Brownfield.u32_add_x86_concrete
#print axioms Brownfield.bytes_u_red
#print axioms Brownfield.u32_add_x86_concrete
