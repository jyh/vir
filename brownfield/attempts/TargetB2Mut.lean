/- STATUS-vir row 521, step 2 (PREDICTIONS-TARGET-B2 TB1): the RED, built before the library file. Not part of the library.
   The layout of X86Concrete.lean with two declared defects, proved by the same tactics:
   - DEFECT 1: `bufN := 4`, below u32_add's needW 5, so `hNm_mut` is decided FALSE;
   - DEFECT 2: BUF at 0x10000000, inside ENV, so `env_buf`'s omega goal is false.
   Declared before its build: exactly these 2 errors, and no other. The `#reduce` lines print the table's needs at a = 5
   and stubHead's byte count, for the library file. -/
import Brownfield.X86Live

namespace Brownfield
open VIRC VIRL1 VIRL2

set_option autoImplicit false

theorem region_toNatM {b a : W} {n : Nat} (hn : b.toNat + n ≤ 2 ^ 64) (h : X86.Region b n a) :
    b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n := by
  obtain ⟨i, hi, rfl⟩ := h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := b.isLt
  omega

def layM : S3.Lay3 where
  envLo := 0x10000000
  envTop := 0x10010000
  env0 := 0x10010000
  stkLo := 0x20000000
  rsp0 := 0x20010000
  ret0 := 0x500000
  buf := 0x10000000
  bufN := 4
  cb := 0x40000000
  stubRet := 0x400023
  live := fun _ => False

theorem layM_vals : layM.envLo.toNat = 0x10000000 ∧ layM.envTop.toNat = 0x10010000 ∧ layM.stkLo.toNat = 0x20000000 ∧
    layM.rsp0.toNat = 0x20010000 ∧ layM.buf.toNat = 0x10000000 ∧ layM.bufN = 4 ∧ layM.cb.toNat = 0x40000000 := by
  decide

theorem layM_ok : layM.Ok where
  env_nowrap := by decide
  stk_nowrap := by decide
  stk_lo_le := by decide
  env0_le_top := by decide
  envlo_le_env0 := by decide
  buf_nowrap := by decide
  cb_nowrap := by decide
  env_stk := by
    intro a h1 h2
    obtain ⟨e1, e2, e3, e4, -, -, -⟩ := layM_vals
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨h2a, h2b⟩ := h2
    omega
  env_buf := by
    intro a h1 h2
    obtain ⟨e1, e2, -, -, e5, e6, -⟩ := layM_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNatM (by omega) h2
    omega
  env_cb := by
    intro a h1 h2
    obtain ⟨e1, e2, -, -, -, -, e7⟩ := layM_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNatM (by omega) h2
    omega
  env_live := by
    rintro a - ⟨c, hc, -⟩
    exact False.elim hc
  stk_buf := by
    intro a h1 h2
    obtain ⟨-, -, e3, e4, e5, e6, -⟩ := layM_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNatM (by omega) h2
    omega
  stk_cb := by
    intro a h1 h2
    obtain ⟨-, -, e3, e4, -, -, e7⟩ := layM_vals
    obtain ⟨h1a, h1b⟩ := h1
    have := region_toNatM (by omega) h2
    omega
  stk_live := by
    rintro a - ⟨c, hc, -⟩
    exact False.elim hc
  buf_cb := by
    intro a h1 h2
    obtain ⟨-, -, -, -, e5, e6, e7⟩ := layM_vals
    have := region_toNatM (by omega) h1
    have := region_toNatM (by omega) h2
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

/-- DEFECT 1's red: u32_add's main code needs 5 buffer words. -/
theorem hNm_mut : S3.needW (lower2T [] (eU 5) []).1 ≤ layM.bufN := by decide

end Brownfield

#reduce (VIRC.lower2T [] (Brownfield.eU 5) []).2.map (fun x => S3.needW x.2)
#reduce S3.bytes (S3.ctxOfU (fun _ => 15) (VIRC.lower2T [] (Brownfield.eU 5) []).2
  (VIRC.lower2T [] (Brownfield.eU 5) []).1 0x400000)
  (S3.stubHead (S3.ctxOfU (fun _ => 15) (VIRC.lower2T [] (Brownfield.eU 5) []).2
    (VIRC.lower2T [] (Brownfield.eU 5) []).1 0x400000))
#print axioms Brownfield.layM_ok
