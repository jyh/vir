/- STATUS-vir row 521, step 3d (PREDICTIONS-TARGET-B6): the every-a theorem from a BOUND on the bytes (≤ 15 per instruction,
   94 instructions), not the exact count. Not part of the library until it is green. No raised limits. Declared before its
   build: no error. -/
import Brownfield.X86Concrete

namespace Brownfield
open VIRC VIRL1 VIRL2

set_option autoImplicit false

theorem blen0_le15 (o : X86.Op) : S3.blen0 ilen15 o ≤ 15 := by
  unfold S3.blen0
  split <;> simp [ilen15]

/-- At ilen 15 every instruction is at most 15 bytes. -/
theorem size_le15 (C : S3.Ctx3) (hC : C.ilen = ilen15) (i : S3.AI) : S3.AI.size C i ≤ 15 := by
  cases i with
  | op o =>
    show max 1 (S3.blen0 C.ilen o) ≤ 15
    rw [hC]
    exact Nat.max_le.mpr ⟨by decide, blen0_le15 o⟩
  | jccA _ _ => show 6 ≤ 15; decide
  | jmpA _ => show 5 ≤ 15; decide
  | callA _ => show 5 ≤ 15; decide

theorem bytes_le15 (C : S3.Ctx3) (hC : C.ilen = ilen15) : ∀ l : List S3.AI, S3.bytes C l ≤ 15 * l.length
  | [] => by rw [S3.bytes_nil]; exact Nat.zero_le _
  | i :: l => by
    rw [S3.bytes_cons, List.length_cons]
    have h1 := size_le15 C hC i
    have h2 := bytes_le15 C hC l
    omega

theorem Cu_ilen (a : Int) : (Cu a).ilen = ilen15 := rfl

theorem len_u (a : Int) : (S3.allCode (Cu a) (lower2T [] (eU a) []).2 (lower2T [] (eU a) []).1).length = 94 := rfl

theorem bytes_u_le (a : Int) :
    S3.bytes (Cu a) (S3.allCode (Cu a) (lower2T [] (eU a) []).2 (lower2T [] (eU a) []).1) ≤ 1410 := by
  have h := bytes_le15 (Cu a) (Cu_ilen a) (S3.allCode (Cu a) (lower2T [] (eU a) []).2 (lower2T [] (eU a) []).1)
  rw [len_u] at h
  omega

/-- hcanon from the bound: the code lies in [base0, base0 + 1410], far below 2^47. -/
theorem hcanon_le (a : Int)
    (hb : S3.bytes (Cu a) (S3.allCode (Cu a) (lower2T [] (eU a) []).2 (lower2T [] (eU a) []).1) ≤ 1410) :
    ∀ x i, (Pu a).at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm (Cu a) base0 (S3.allCode (Cu a) (lower2T [] (eU a) []).2 (lower2T [] (eU a) []).1) :=
    X86.at?_mem_at h
  have hb0 : base0.toNat = 0x400000 := by decide
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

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
    (L := layU) rfl rfl (fun _ => (by decide : 1 ≤ 15)) (by have := bytes_u_le a; omega) (by rw [needMain_u]; decide)
    (fun x hx => of_decide_eq_true (List.all_eq_true.mp (needTbl_u a) x hx)) layU_ok (hcanon_le a (bytes_u_le a)) retc
    (by rw [stubBytes_u]; decide) hD hrip hs hev

end Brownfield

#check @Brownfield.u32_add_x86_concrete
#print axioms Brownfield.bytes_le15
#print axioms Brownfield.len_u
#print axioms Brownfield.u32_add_x86_concrete
