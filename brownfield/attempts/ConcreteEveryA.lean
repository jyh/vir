/- STATUS-vir row 521, step 2 (PREDICTIONS-TARGET-B2 TB5), the every-a theorem, MOVED OUT of Brownfield/X86Concrete.lean after
   three builds in which the byte count at a FREE a did not close. This file is a record; it is not part of the library.
   - bf-066: `bytes_u … = 1274 := rfl` at the default limits reached maxRecDepth (and the heartbeat cap).
   - bf-067: the same, with maxRecDepth 200000 and heartbeats bounded at 4,000,000: the heartbeat cap.
   - bf-068: `Nat.beq … 1274 = true := rfl` (evaluation by whnf) at the same limits: the heartbeat cap.
   At a = 5 the same byte count closes by `decide` (X86Concrete.bytes5), and at a free a, `needW main = 5`, the table's needs
   and stubHead's 35 bytes close by `rfl` (X86Concrete). Something in the byte count of the CODE inspects `a` (or makes
   whnf search); that is not diagnosed here. Everything below the byte count is the proof the library would carry. -/
import Brownfield.X86Concrete

namespace Brownfield
open VIRC VIRL1 VIRL2

set_option autoImplicit false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem bytes_u_beq (a : Int) :
    Nat.beq (S3.bytes (Cu a) (S3.allCode (Cu a) (lower2T [] (eU a) []).2 (lower2T [] (eU a) []).1)) 1274 = true := rfl

theorem bytes_u (a : Int) :
    S3.bytes (Cu a) (S3.allCode (Cu a) (lower2T [] (eU a) []).2 (lower2T [] (eU a) []).1) = 1274 :=
  Nat.eq_of_beq_eq_true (bytes_u_beq a)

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
    (L := layU) rfl rfl (fun _ => (by decide : 1 ≤ 15)) (by rw [bytes_u]; decide) (by rw [needMain_u]; decide)
    (fun x hx => of_decide_eq_true (List.all_eq_true.mp (needTbl_u a) x hx)) layU_ok (hcanon_u a (bytes_u a)) retc
    (by rw [stubBytes_u]; decide) hD hrip hs hev

end Brownfield

#print axioms Brownfield.u32_add_x86_concrete
