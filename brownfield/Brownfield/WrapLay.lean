/-
  Rows 1000 and 1001 (PREDICTIONS-WRAPPER): the work area of the wrapper, its store and its layout. GENERIC in the work pointer w and the length.
  The work area, in bytes from w (8-aligned, all of it below 2^47, `WorkOk`):
    [0, 2048)      zlib's table, 256 cells (region g)            [2048, 2080)  the control block
    [2080, 2144)   the saved registers and the return address, 8 cells (region f)   [2144, 2264)  the operand buffer, 15 words
    [2264, 4376)   ENV, env0 at 4328 (six words above it)        [4376, 4504)  STACK, rsp0 at 4496
    [4504, 4504 + 8 (len + 1))   the cells of the copy, one for each byte and one more (region b)
  - `wst`: the store, `st3` of the three regions; `wlay`: the layout, its live cells the store's; `wlay_ok`: it is a layout (`Lay3.Ok`).
-/
import Brownfield.WrapStore
import Brownfield.Behind

namespace Brownfield.WL
open VIRC X86 S3 VIRL2 Brownfield.LoaderB Brownfield.WS Brownfield.BH

def bB (w : W) : Int := ((w.toNat + 4504) / 8 : Nat)
def gB (w : W) : Int := (w.toNat / 8 : Nat)
def fB (w : W) : Int := ((w.toNat + 2080) / 8 : Nat)

/-- The wrapper's store: the cells of the copy at b, the table at g, the saved registers at f. -/
def wst (w : W) (len : Nat) (fb fg fs : Int → Int) : Store := st3 (bB w) (len + 1) fb (gB w) 256 fg (fB w) 8 fs

/-- The premise on the work area. -/
def WorkOk (w : W) (len : Nat) : Prop := w.toNat % 8 = 0 ∧ w.toNat + 4504 + 8 * (len + 1) ≤ 2 ^ 47

section
variable {w : W} {len : Nat} {fb fg fs : Int → Int}

theorem apart3 (h : WorkOk w len) : Apart3 (bB w) (len + 1) (gB w) 256 (fB w) 8 := by
  obtain ⟨h8, hf⟩ := h; unfold Apart3 bB gB fB; omega

theorem wst_wf (h : WorkOk w len) : (wst w len fb fg fs).WF := st3_wf (apart3 h)

theorem wst_placed (h : WorkOk w len) : Placed (wst w len fb fg fs) := by
  obtain ⟨h8, hf⟩ := h
  exact st3_placed (by unfold bB; omega) (by unfold gB; omega) (by unfold fB; omega)

theorem scaleLay_bB (h : WorkOk w len) : scaleLay (bB w) = w + BitVec.ofNat 64 4504 := by
  obtain ⟨h8, hf⟩ := h
  apply BitVec.eq_of_toNat_eq
  rw [scaleLay_toNat (by unfold bB; omega) (by unfold bB; omega), add_toNat (by omega)]; unfold bB; omega

theorem scaleLay_gB (h : WorkOk w len) : scaleLay (gB w) = w := by
  obtain ⟨h8, hf⟩ := h
  apply BitVec.eq_of_toNat_eq
  rw [scaleLay_toNat (by unfold gB; omega) (by unfold gB; omega)]; unfold gB; omega

theorem scaleLay_fB (h : WorkOk w len) : scaleLay (fB w) = w + BitVec.ofNat 64 2080 := by
  obtain ⟨h8, hf⟩ := h
  apply BitVec.eq_of_toNat_eq
  rw [scaleLay_toNat (by unfold fB; omega) (by unfold fB; omega), add_toNat (by omega)]; unfold fB; omega

/-- Every live cell lies in one of the three intervals. -/
theorem live_wst (h : WorkOk w len) {c : W} (hc : VIRBridge.Live (wst w len fb fg fs) scaleLay c) :
    (w.toNat + 4504 ≤ c.toNat ∧ c.toNat + 8 ≤ w.toNat + 4504 + 8 * (len + 1)) ∨ (w.toNat ≤ c.toNat ∧ c.toNat + 8 ≤ w.toNat + 2048) ∨
      (w.toNat + 2080 ≤ c.toNat ∧ c.toNat + 8 ≤ w.toNat + 2144) := by
  obtain ⟨p, n, i, hp, hi, rfl⟩ := hc
  have h' := h
  obtain ⟨h8, hf⟩ := h'
  rw [wst, st3_R] at hp
  split_ifs at hp with g1 g2 g3 <;> cases hp
  · subst g1; rw [scaleLay_bB h, cellAddr_toNat _ _ (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega
  · subst g2; rw [scaleLay_gB h, cellAddr_toNat _ _ (by omega)]; omega
  · subst g3; rw [scaleLay_fB h, cellAddr_toNat _ _ (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega

theorem region_toNat' {b a : W} {n : Nat} (hn : b.toNat + n ≤ 2 ^ 64) (h : X86.Region b n a) :
    b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n := by
  obtain ⟨i, hi, rfl⟩ := h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := b.isLt
  omega

end

/-- The wrapper's layout. -/
def wlay (w : W) (len : Nat) (ret0 stubRet : W) (fb fg fs : Int → Int) : Lay3 where
  envLo := w + BitVec.ofNat 64 2264
  envTop := w + BitVec.ofNat 64 4376
  env0 := w + BitVec.ofNat 64 4328
  stkLo := w + BitVec.ofNat 64 4376
  rsp0 := w + BitVec.ofNat 64 4496
  ret0 := ret0
  buf := w + BitVec.ofNat 64 2144
  bufN := 15
  cb := w + BitVec.ofNat 64 2048
  stubRet := stubRet
  live := VIRBridge.Live (wst w len fb fg fs) scaleLay

theorem wlay_ok {w : W} {len : Nat} {ret0 stubRet : W} {fb fg fs : Int → Int} (h : WorkOk w len) (hcl : CellsInR (wst w len fb fg fs)) :
    (wlay w len ret0 stubRet fb fg fs).Ok := by
  have h' := h
  obtain ⟨h8, hf⟩ := h'
  have e1 : (w + BitVec.ofNat 64 2264).toNat = w.toNat + 2264 := add_toNat (by omega)
  have e2 : (w + BitVec.ofNat 64 4376).toNat = w.toNat + 4376 := add_toNat (by omega)
  have e3 : (w + BitVec.ofNat 64 4328).toNat = w.toNat + 4328 := add_toNat (by omega)
  have e4 : (w + BitVec.ofNat 64 4496).toNat = w.toNat + 4496 := add_toNat (by omega)
  have e5 : (w + BitVec.ofNat 64 2144).toNat = w.toNat + 2144 := add_toNat (by omega)
  have e6 : (w + BitVec.ofNat 64 2048).toNat = w.toNat + 2048 := add_toNat (by omega)
  have hbuf : ∀ a, inBuf (wlay w len ret0 stubRet fb fg fs) a → w.toNat + 2144 ≤ a.toNat ∧ a.toNat < w.toNat + 2264 := by
    intro a ha; have := region_toNat' (by simp only [wlay]; rw [e5]; omega) ha; simp only [wlay] at this; rw [e5] at this; omega
  have hcb : ∀ a, inCb (wlay w len ret0 stubRet fb fg fs) a → w.toNat + 2048 ≤ a.toNat ∧ a.toNat < w.toNat + 2080 := by
    intro a ha; have := region_toNat' (by simp only [wlay]; rw [e6]; omega) ha; simp only [wlay] at this; rw [e6] at this; omega
  have hlive : ∀ a, inLive (wlay w len ret0 stubRet fb fg fs) a →
      (w.toNat + 4504 ≤ a.toNat ∧ a.toNat < w.toNat + 4504 + 8 * (len + 1)) ∨ (w.toNat ≤ a.toNat ∧ a.toNat < w.toNat + 2048) ∨
        (w.toNat + 2080 ≤ a.toNat ∧ a.toNat < w.toNat + 2144) := by
    rintro a ⟨c, hc, hr⟩
    have hl := live_wst h hc
    have := region_toNat' (by omega) hr
    omega
  have henv : ∀ a, inEnv (wlay w len ret0 stubRet fb fg fs) a → w.toNat + 2264 ≤ a.toNat ∧ a.toNat < w.toNat + 4376 := by
    intro a ha; simp only [inEnv, wlay] at ha; rw [e1, e2] at ha; exact ha
  have hstk : ∀ a, inStk (wlay w len ret0 stubRet fb fg fs) a → w.toNat + 4376 ≤ a.toNat ∧ a.toNat < w.toNat + 4504 := by
    intro a ha; simp only [inStk, wlay] at ha; rw [e2, e4] at ha; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_,
    fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_, ?_⟩
  · simp only [wlay]; rw [e1, e2]; omega
  · simp only [wlay]; rw [e4]; omega
  · simp only [wlay]; rw [e2, e4]; omega
  · simp only [wlay]; rw [e3, e2]; omega
  · simp only [wlay]; rw [e1, e3]; omega
  · simp only [wlay]; rw [e5]; omega
  · simp only [wlay]; rw [e6]; omega
  · have := henv a h1; have := hstk a h2; omega
  · have := henv a h1; have := hbuf a h2; omega
  · have := henv a h1; have := hcb a h2; omega
  · have := henv a h1; have := hlive a h2; omega
  · have := hstk a h1; have := hbuf a h2; omega
  · have := hstk a h1; have := hcb a h2; omega
  · have := hstk a h1; have := hlive a h2; omega
  · have := hbuf a h1; have := hcb a h2; omega
  · have := hbuf a h1; have := hlive a h2; omega
  · have := hcb a h1; have := hlive a h2; omega
  · exact VIRBridge.sep_of_layout (loader_ok (wst_wf h) (wst_placed h) hcl).1

end Brownfield.WL

#print axioms Brownfield.WL.apart3
#print axioms Brownfield.WL.live_wst
#print axioms Brownfield.WL.wlay_ok
