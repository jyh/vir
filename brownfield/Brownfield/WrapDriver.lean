/-
  Rows 1000 and 1001 (DESIGN-WRAPPER-CODE.md, step 3): the state at the call is a start state of the compiled crc32_z (`DriverCall`).
  - `driver_of`: a running state with memF (WrapRep.lean) and r14, rbx, r12, rsp at buf, cb, env0, rsp0 meets `DriverCall` for the layout
    `wlay` (WrapLay.lean), the six words of `crc32_x86_fn` (scaleLay g, 256, scaleLay b, len + 1, crc, len) and the store `wst`.
-/
import Brownfield.WrapRun

namespace Brownfield.WR
open VIRC X86 S3 VIRL2 Brownfield.BH Brownfield.LoaderB Brownfield.WS Brownfield.WL Brownfield.WM

/-- **driver_of.** -/
theorem driver_of {sF : Cpu} {m0 : Mem} {regs : Regs} {w buf X stubRet : W} {n : Nat} {crcI lenI : Int}
    (h : WorkOk w n) (hb : BufApart buf w n) (hlen : BitVec.ofInt 64 lenI = BitVec.ofNat 64 n)
    (hst : sF.stopped = false) (hm : sF.mem = memF m0 regs w buf (BitVec.ofInt 64 crcI) (BitVec.ofNat 64 n) X n)
    (h14 : sF.regs.get .r14 = w + BitVec.ofNat 64 2144) (hbx : sF.regs.get .rbx = w + BitVec.ofNat 64 2048)
    (h12 : sF.regs.get .r12 = w + BitVec.ofNat 64 4328) (hsp : sF.regs.get .rsp = w + BitVec.ofNat 64 4496) :
    DriverCall (wlay w n X stubRet (fbW m0 buf w n) (fgW m0 w) (fsW regs w))
      [scaleLay (gB w), BitVec.ofNat 64 256, scaleLay (bB w), BitVec.ofNat 64 (n + 1), BitVec.ofInt 64 crcI, BitVec.ofInt 64 lenI]
      (scaleMem (wst w n (fbW m0 buf w n) (fgW m0 w) (fsW regs w))) sF := by
  have h' := h
  obtain ⟨h8, hf⟩ := h'
  have bF : ((w + BitVec.ofNat 64 4504) + BitVec.ofNat 64 n * 8 : W).toNat = w.toNat + 4504 + 8 * n := by
    rw [ofNat_mul8 n, wtoNat (by rw [wtoNat (by omega)]; omega), wtoNat (by omega)]
  -- a word at address v, below the copy and outside rsp0: what mem3 holds there
  have below : ∀ v : W, v.toNat + 8 ≤ w.toNat + 4496 →
      sF.mem.readN v 8 = (mem3 m0 regs w (BitVec.ofInt 64 crcI) (BitVec.ofNat 64 n)).readN v 8 := by
    intro v hv
    rw [hm, memF]; simp only [Mem.writeSize, Size.bytes]
    rw [VIRBridge.readN_writeN_apart _ _ _ _ (apart_toNat (by rw [wtoNat (by omega)]; omega) (by omega) (by rw [wtoNat (by omega)]; omega)),
      VIRBridge.readN_writeN_apart _ _ _ _ (apart_toNat (by rw [bF]; omega) (by omega) (by rw [bF]; omega)),
      putN_far _ _ _ _ _ (by rw [wtoNat (by omega)]; omega) (by omega) (by rw [wtoNat (by omega)]; omega)]
  have e2064 : (w + BitVec.ofNat 64 2064).toNat = w.toNat + 2064 := wtoNat (by omega)
  have e4328 : (w + BitVec.ofNat 64 4328).toNat = w.toNat + 4328 := wtoNat (by omega)
  -- the control block's two words
  have cbw : ∀ j, j < 2 → sF.mem.readN (w + BitVec.ofNat 64 2064 + BitVec.ofNat 64 (8 * j)) 8 = fcb w j := by
    intro j hj
    rw [below _ (by rw [wtoNat (by rw [e2064]; omega), e2064]; omega), mem3,
      putN_far _ _ _ _ _ (by rw [e4328]; omega) (by rw [wtoNat (by rw [e2064]; omega), e2064]; omega)
        (by rw [e4328, wtoNat (by rw [e2064]; omega), e2064]; omega),
      putN_at _ _ _ _ _ hj (by rw [e2064]; omega)]
  -- the six words of ENV
  have envw : ∀ j, j < 6 → sF.mem.readN (w + BitVec.ofNat 64 4328 + BitVec.ofNat 64 (8 * j)) 8 = fenv w (BitVec.ofInt 64 crcI) (BitVec.ofNat 64 n) j := by
    intro j hj
    rw [below _ (by rw [wtoNat (by rw [e4328]; omega), e4328]; omega), mem3, putN_at _ _ _ _ _ hj (by rw [e4328]; omega)]
  have ecb : ∀ c : Nat, c < 16 → w + BitVec.ofNat 64 2048 + BitVec.ofNat 64 (16 + c) = w + BitVec.ofNat 64 2064 + BitVec.ofNat 64 c := by
    intro c hc; apply BitVec.eq_of_toNat_eq
    rw [wtoNat (by rw [wtoNat (by omega)]; omega), wtoNat (by omega), wtoNat (by rw [e2064]; omega), e2064]; omega
  refine ⟨hst, h14, hbx, h12, hsp, ?_, ?_, ?_, (by rw [hm]; exact rep_final h hb), ?_, ?_, ?_⟩
  · -- the return address at rsp0
    show sF.mem.readN (w + BitVec.ofNat 64 4496) 8 = X
    rw [hm, memF]; simp only [Mem.writeSize, Size.bytes]; exact VIRBridge.readN_writeN _ _ _
  · show sF.mem.readN (w + BitVec.ofNat 64 2048 + 16) 8 = w + BitVec.ofNat 64 2264
    have := ecb 0 (by omega); simp only [Nat.add_zero] at this
    rw [show (16 : W) = BitVec.ofNat 64 16 from rfl, this, show BitVec.ofNat 64 0 = BitVec.ofNat 64 (8 * 0) from rfl, cbw 0 (by omega)]; rfl
  · show sF.mem.readN (w + BitVec.ofNat 64 2048 + 24) 8 = w + BitVec.ofNat 64 4376
    have := ecb 8 (by omega)
    rw [show (24 : W) = BitVec.ofNat 64 (16 + 8) from rfl, this, show BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * 1) from rfl, cbw 1 (by omega)]; rfl
  · intro j hj
    show sF.mem.readN (w + BitVec.ofNat 64 4328 + BitVec.ofNat 64 (8 * j)) 8 = _
    rw [envw j (by simpa using hj)]
    rcases j with _ | _ | _ | _ | _ | _ | j
    · exact (scaleLay_gB h).symm
    · rfl
    · exact (scaleLay_bB h).symm
    · show BitVec.ofNat 64 n + BitVec.ofNat 64 1 = BitVec.ofNat 64 (n + 1)
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add] <;> omega
    · rfl
    · exact hlen.symm
    · simp only [List.length_cons, List.length_nil] at hj; omega
  · show (w + BitVec.ofNat 64 4328).toNat + 8 * 6 ≤ (w + BitVec.ofNat 64 4376).toNat
    rw [e4328, wtoNat (by omega)]
  · show (w + BitVec.ofNat 64 4376).toNat + 16 ≤ (w + BitVec.ofNat 64 4496).toNat
    rw [wtoNat (by omega), wtoNat (by omega)]; omega

end Brownfield.WR

#print axioms Brownfield.WR.driver_of
