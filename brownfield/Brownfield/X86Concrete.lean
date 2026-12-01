/-
  STATUS-vir row 521, step 2 (PREDICTIONS-TARGET-B2): u32_add on ONE concrete layout. Every target-side premise of
  `u32_add_x86_proved'` is discharged except the caller's state (`hD`, `hrip`), which is the calling contract:
  - `ilen15`: a PADDED encoding (every non-branch op is 15 bytes, x86's maximum length); it is not x86lean's encoder;
  - `base0 = 0x400000`, and `layU`: ENV, STACK, BUF and CB in ascending, disjoint ranges below 2^31, no live L2 cell;
  - `layU_ok` (`Lay3.Ok`'s 18 fields), `canonical_of_lt` and `asm_at_le` (general), hcanon from them and the byte count.
  `u32_add_x86_concrete5` is the instance a = 5, every premise by `decide`. `u32_add_x86_concrete` is every a in range, from a
  BOUND on the code's bytes (the exact count at a free a did not close; RESULTS-TARGET-B3). The red came first:
  attempts/TargetB2Mut.lean.
-/
import Brownfield.X86Live

namespace Brownfield
open VIRC VIRL1 VIRL2

/-- A padded encoding: every non-branch op is 15 bytes. Branches keep S3-E's fixed rel32 lengths. -/
def ilen15 : X86.Op → Nat := fun _ => 15

def base0 : W := 0x400000

/-- One concrete S3-M placement: ENV [0x10000000, 0x10010000) with ρ₀ = [] (env0 = envTop), STACK up to 0x20010000 + 8,
BUF 16 words at 0x30000000, CB at 0x40000000; the driver's return address 0x500000; the stub's return point base0 + 35
(stubHead at ilen 15: mov 15, push 15, call 5); no live L2 cell. -/
def layU : S3.Lay3 where
  envLo := 0x10000000
  envTop := 0x10010000
  env0 := 0x10010000
  stkLo := 0x20000000
  rsp0 := 0x20010000
  ret0 := 0x500000
  buf := 0x30000000
  bufN := 16
  cb := 0x40000000
  stubRet := 0x400023
  live := fun _ => False

/-- A region that does not wrap holds exactly the addresses in [b, b + n). -/
theorem region_toNat {b a : W} {n : Nat} (hn : b.toNat + n ≤ 2 ^ 64) (h : X86.Region b n a) :
    b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n := by
  obtain ⟨i, hi, rfl⟩ := h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := b.isLt
  omega

theorem layU_vals : layU.envLo.toNat = 0x10000000 ∧ layU.envTop.toNat = 0x10010000 ∧ layU.stkLo.toNat = 0x20000000 ∧
    layU.rsp0.toNat = 0x20010000 ∧ layU.buf.toNat = 0x30000000 ∧ layU.bufN = 16 ∧ layU.cb.toNat = 0x40000000 := by
  decide

theorem layU_ok : layU.Ok where
  env_nowrap := by decide
  stk_nowrap := by decide
  stk_lo_le := by decide
  env0_le_top := by decide
  envlo_le_env0 := by decide
  buf_nowrap := by decide
  cb_nowrap := by decide
  env_stk := by
    intro a h1 h2
    obtain ⟨e1, e2, e3, e4, -, -, -⟩ := layU_vals
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨h2a, h2b⟩ := h2
    omega
  env_buf := by
    intro a h1 h2
    obtain ⟨e1, e2, -, -, e5, e6, -⟩ := layU_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  env_cb := by
    intro a h1 h2
    obtain ⟨e1, e2, -, -, -, -, e7⟩ := layU_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  env_live := by
    rintro a - ⟨c, hc, -⟩
    exact False.elim hc
  stk_buf := by
    intro a h1 h2
    obtain ⟨-, -, e3, e4, e5, e6, -⟩ := layU_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  stk_cb := by
    intro a h1 h2
    obtain ⟨-, -, e3, e4, -, -, e7⟩ := layU_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNat (by omega) h2
    omega
  stk_live := by
    rintro a - ⟨c, hc, -⟩
    exact False.elim hc
  buf_cb := by
    intro a h1 h2
    obtain ⟨-, -, -, -, e5, e6, e7⟩ := layU_vals
    have := region_toNat (by omega) h1
    have := region_toNat (by omega) h2
    omega
  buf_live := by
    rintro a - ⟨c, hc, -⟩
    exact False.elim hc
  cb_live := by
    rintro a - ⟨c, hc, -⟩
    exact False.elim hc
  live_sep := by
    intro a a' h
    exact False.elim h

/-- A word below 2^47 is canonical: bits 63:47 are all zero. -/
theorem canonical_of_lt {v : W} (h : v.toNat < 2 ^ 47) : X86.canonical v = true := by
  have h0 : v >>> 47 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
    rfl
  simp [X86.canonical, h0]

/-- Every address a placed list defines lies in [pc, pc + its bytes], when that does not wrap. -/
theorem asm_at_le (C : S3.Ctx3) (pc : W) (l : List S3.AI) (hpc : pc.toNat + S3.bytes C l < 2 ^ 64)
    {a : W} {i : X86.Instr} (hm : (a, i) ∈ S3.asm C pc l) : a.toNat ≤ pc.toNat + S3.bytes C l := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hm
  have hj' : j < l.length := by rwa [S3.asm_length] at hj
  rw [S3.asm_getElem C pc l j hj'] at he
  have ha : S3.addrAt C pc l j = a := congrArg Prod.fst he
  subst ha
  have hle := S3.bytes_take_le C l j
  simp only [S3.addrAt, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := pc.isLt
  omega

/-- u32_add's lowering at `a`: the context and the program, on ilen15 and base0. -/
def Cu (a : Int) : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T [] (eU a) []).2 (lower2T [] (eU a) []).1 base0
def Pu (a : Int) : X86.Program := S3.lower3u ilen15 (lower2T [] (eU a) []).2 (lower2T [] (eU a) []).1 base0

/-- hcanon from the byte count: the code lies in [base0, base0 + 1274], far below 2^47. -/
theorem hcanon_u (a : Int)
    (hb : S3.bytes (Cu a) (S3.allCode (Cu a) (lower2T [] (eU a) []).2 (lower2T [] (eU a) []).1) = 1274) :
    ∀ x i, (Pu a).at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm (Cu a) base0 (S3.allCode (Cu a) (lower2T [] (eU a) []).2 (lower2T [] (eU a) []).1) :=
    X86.at?_mem_at h
  have hb0 : base0.toNat = 0x400000 := by decide
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

/-! ### a = 5: every premise by `decide` -/

set_option maxRecDepth 200000 in
theorem bytes5 : S3.bytes (Cu 5) (S3.allCode (Cu 5) (lower2T [] (eU 5) []).2 (lower2T [] (eU 5) []).1) = 1274 := by
  decide

theorem needMain5 : S3.needW (lower2T [] (eU 5) []).1 ≤ layU.bufN := by decide

theorem needTbl5 : ∀ x ∈ (lower2T [] (eU 5) []).2, S3.needW x.2 ≤ layU.bufN := by decide

theorem stub5 : layU.stubRet = base0 + BitVec.ofNat 64 (S3.bytes (Cu 5) (S3.stubHead (Cu 5))) := by decide

theorem retc : X86.canonical layU.ret0 = true := by decide

/-- **u32_add_x86_concrete5.** `u32_add_x86_proved'` at a = 5 on `layU`, ilen15 and base0: what remains is the caller's state
(`hD`, `hrip`) and the source run. -/
theorem u32_add_x86_concrete5 {lay : Int → W} {m : WMem} {s : X86.Cpu}
    (hD : S3.DriverCall layU [] m s) (hrip : s.rip = base0)
    {aR : Atom₂} {σ' : Store} {w : Atom₂}
    (hs : Steps₂ (eU 5, Store.empty) (.ret aR, σ')) (hev : Atom.eval aR = some w) :
    w = .const (.bits .w32 (BitVec.ofInt 32 5 + 1 : BitVec 32)) ∧ ∃ mm,
      (∃ W', S3.R3 (Cu 5) (Pu 5) layU W' (X86.runP (Pu 5) mm s) ∧
        ((∃ ws m', W' = (.done ws, m') ∧ VRel (lower2T [] (eU 5) []).2 lay σ' b32T (valOf w) ws) ∨ W'.1 = .ovf)) ∨
      (∃ j Wr, WN (lower2T [] (eU 5) []).2 j (.run (lower2T [] (eU 5) []).1 [] [], m) Wr ∧
        S3.ResWhy layU Wr.1 ∧ S3.ResExit layU (X86.runP (Pu 5) mm s)) :=
  u32_add_x86_proved' 5 (by decide) (lay := lay) (m := m) (ilen := ilen15) (base := base0) (C := Cu 5) (P := Pu 5)
    (L := layU) rfl rfl (fun _ => (by decide : 1 ≤ 15)) (by rw [bytes5]; decide) needMain5 needTbl5 layU_ok
    (hcanon_u 5 bytes5) retc stub5 hD hrip hs hev

/-! ### every a (RESULTS-TARGET-B3, PREDICTIONS-TARGET-B6)

The EXACT byte count at a free a did not close by any of five methods. Each asked the elaborator to equate it with 1274
(attempts/ConcreteEveryA.lean, -A2.lean). The premises need only a BOUND: at ilen 15 every instruction is at most 15 bytes,
and the code has 94 instructions (`rfl` at a free a), so bytes ≤ 1410. -/

-- bf-073: `split` over the match on x86lean's 113-constructor `Op` reached the default maxRecDepth (the only error there).
set_option maxRecDepth 100000 in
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

theorem needMain_u (a : Int) : S3.needW (lower2T [] (eU a) []).1 = 5 := rfl

theorem needTbl_u (a : Int) : ((lower2T [] (eU a) []).2.all fun x => decide (S3.needW x.2 ≤ 16)) = true := rfl

theorem stubBytes_u (a : Int) : S3.bytes (Cu a) (S3.stubHead (Cu a)) = 35 := rfl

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

#check @Brownfield.u32_add_x86_concrete5
#check @Brownfield.u32_add_x86_concrete
#print axioms Brownfield.blen0_le15
#print axioms Brownfield.bytes_le15
#print axioms Brownfield.len_u
#print axioms Brownfield.hcanon_le
#print axioms Brownfield.u32_add_x86_concrete
#print axioms Brownfield.layU_ok
#print axioms Brownfield.canonical_of_lt
#print axioms Brownfield.asm_at_le
#print axioms Brownfield.hcanon_u
#print axioms Brownfield.u32_add_x86_concrete5
#print axioms Brownfield.needMain_u
#print axioms Brownfield.needTbl_u
#print axioms Brownfield.stubBytes_u
