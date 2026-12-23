/-
  Rows 1000 and 1001 (DESIGN-WRAPPER-CODE.md, step 5, the composition): the compiled program's final state meets the epilogue's premises.
  GENERIC in the work pointer, the length and the registers saved.
  - `sav_cells`: in a final state of a compiled run (R3 `.done`) for the layout `wlay`, whose word memory holds a store σq ⊎ σf with σf the
    save region of `fsW regs w`, the eight words at cb + 32 + 8 k are the saved registers (each is a live cell: `Rep`; its value: `MemRel`);
  - `crc_word`: a 64-bit value's one word, at buf, is that value (`VRel` and `WordsAt`);
  - `wrap_done`: after the epilogue and `ret`, the machine runs at the saved return address, rsp 8 above the saved rsp, rax the value, and
    rbx, rbp, r12 to r15 the saved ones.
-/
import Brownfield.WrapEpi
import Brownfield.S2B.Sim2T

namespace Brownfield.WR
open VIRC X86 S3 VIRL2 Brownfield.BH Brownfield.LoaderB Brownfield.WS Brownfield.WL Brownfield.WM

/-- A cell of σf in σq ⊎ σf, the two disjoint. -/
theorem union_H_right {σq σf : Store} (hd : Store.Disj σq σf) {a : Int} (ha : a ∈ σf.H) : (σq ⊎ σf).H.lookup a = σf.H.lookup a := by
  show (σq.H ∪ σf.H).lookup a = _
  exact Finmap.lookup_union_right (fun h => hd.1 a h ha)

/-- A region of σf in σq ⊎ σf, the two disjoint. -/
theorem union_R_right {σq σf : Store} (hd : Store.Disj σq σf) {q : Int} (hq : q ∈ σf.R) : (σq ⊎ σf).R.lookup q = σf.R.lookup q := by
  show (σq.R ∪ σf.R).lookup q = _
  exact Finmap.lookup_union_right (fun h => hd.2 q h hq)

/-- **sav_cells.** -/
theorem sav_cells {C : Ctx3} {p : Program} {w X stubRet : W} {n : Nat} {fb fg : Int → Int} {regs : Regs} {ws : List W} {m' : WMem}
    {sR : Cpu} {σq : Store}
    (h : WorkOk w n) (hR : R3 C p (wlay w n X stubRet fb fg (fsW regs w)) (.done ws, m') sR)
    (hm : MemRel scaleLay (σq ⊎ regSt (fB w) 8 (fsW regs w)) m') (hd : Store.Disj σq (regSt (fB w) 8 (fsW regs w))) :
    ∀ k, k < 8 → rd sR.mem (w + BitVec.ofNat 64 2048 + BitVec.ofNat 64 (32 + 8 * k)) = regs.get (savReg k) := by
  intro k hk
  have h' := h
  obtain ⟨h8, hf⟩ := h'
  obtain ⟨-, ⟨-, -, -, hrep⟩, -, -⟩ := hR
  have hf' : (scaleLay (fB w)).toNat = w.toNat + 2080 := by rw [scaleLay_fB h, wtoNat (by omega)]
  have ea := cell_eq (c := 2080) (i := k) (by omega) hf'
  have eb : w + BitVec.ofNat 64 2048 + BitVec.ofNat 64 (32 + 8 * k) = cellAddr (scaleLay (fB w)) (BitVec.ofNat 64 k) := by
    rw [ea]
    apply BitVec.eq_of_toNat_eq
    have t1 : (w + BitVec.ofNat 64 2048 + BitVec.ofNat 64 (32 + 8 * k)).toNat = w.toNat + 2048 + (32 + 8 * k) := by
      rw [wtoNat (by rw [wtoNat (by omega)]; omega), wtoNat (by omega)]
    have t2 : (w + BitVec.ofNat 64 2080 + BitVec.ofNat 64 (8 * k)).toNat = w.toNat + 2080 + 8 * k := by
      rw [wtoNat (by rw [wtoNat (by omega)]; omega), wtoNat (by omega)]
    rw [t1, t2]; omega
  -- the cell is live in the store the run started from
  have hl : VIRBridge.Live (wst w n fb fg (fsW regs w)) scaleLay (cellAddr (scaleLay (fB w)) (BitVec.ofNat 64 k)) := by
    refine ⟨fB w, 8, k, ?_, hk, rfl⟩
    rw [wst, st3_R, if_neg (show fB w ≠ bB w by unfold fB bB; omega), if_neg (show fB w ≠ gB w by unfold fB gB; omega), if_pos rfl]
  have hr := hrep _ hl
  -- and its value is σf's
  have hin : Store.InRegion (fB w + k) (fB w) 8 := by unfold Store.InRegion; omega
  have hR' : (σq ⊎ regSt (fB w) 8 (fsW regs w)).R.lookup (fB w) = some 8 := by
    rw [union_R_right hd ((mem_regSt_R _ _ _ _).2 rfl), regSt_R, if_pos rfl]
  have hH' : (σq ⊎ regSt (fB w) 8 (fsW regs w)).H.lookup (fB w + k) = some (fsW regs w (fB w + k)) := by
    rw [union_H_right hd ((mem_regSt_H _ _ _ _).2 hin), regSt_H, if_pos hin]
  have hv := hm (fB w) 8 hR' k hk _ hH'
  show sR.mem.readN _ 8 = _
  rw [eb, hr, hv]
  unfold fsW
  have ei : (fB w + (k : Int) - fB w).toNat = k := by omega
  rw [ei, BitVec.ofInt_toInt]

/-- **crc_word.** A 64-bit value's one word, at a. -/
theorem crc_word {T : Table} {lay : Int → W} {σ : Store} {k : BitVec 64} {ws : List W} {m : Mem} {a : W}
    (hv : VIRC.B.VRel T lay σ (.base (.bits .w64)) (valOf (.const (.bits .w64 k) : Atom₂)) ws) (hw : WordsAt m a ws) :
    rd m (a + BitVec.ofNat 64 0) = k := by
  have hv' : VIRC.B.VRel T lay σ (.base (.bits .w64)) (Val.const (.bits .w64 k)) ws := hv
  cases hv'
  have e := hw 0 (by simp)
  show m.readN (a + BitVec.ofNat 64 (8 * 0)) 8 = k
  rw [e]
  simp only [List.getElem_cons_zero]
  exact BitVec.setWidth_eq k

/-- **wrap_done.** From a final state of the compiled run for `wlay` (the store's save region holding `regs`' saved registers, the result a
64-bit value k): after the epilogue and its `ret`, the machine runs at the saved return address (r9 at the save), rsp 8 above the saved rsp,
rax = k, and rbx, rbp, r12 to r15 the saved ones. The return address's being canonical is the caller's premise. -/
theorem wrap_done {C : Ctx3} {p : Program} {w X stubRet : W} {n : Nat} {fb fg : Int → Int} {regs : Regs} {ws : List W} {m' : WMem}
    {sR : Cpu} {σq σ' : Store} {T : Table} {k : BitVec 64}
    (h : WorkOk w n) (hR : R3 C p (wlay w n X stubRet fb fg (fsW regs w)) (.done ws, m') sR)
    (hm : MemRel scaleLay (σq ⊎ regSt (fB w) 8 (fsW regs w)) m') (hd : Store.Disj σq (regSt (fB w) 8 (fsW regs w)))
    (hv : VIRC.B.VRel T scaleLay σ' (.base (.bits .w64)) (valOf (.const (.bits .w64 k) : Atom₂)) ws)
    (hc : CodeAt C p X (epiL.map SL.ai ++ [.op .ret])) (hcan : canonical (regs.get .r9) = true) :
    (runP p (epiL.length + 1) sR).stopped = false ∧ (runP p (epiL.length + 1) sR).rip = regs.get .r9 ∧
      (runP p (epiL.length + 1) sR).regs.get .rsp = regs.get .rsp + 8 ∧ (runP p (epiL.length + 1) sR).regs.get .rax = k ∧
      (runP p (epiL.length + 1) sR).regs.get .rbx = regs.get .rbx ∧ (runP p (epiL.length + 1) sR).regs.get .rbp = regs.get .rbp ∧
      (runP p (epiL.length + 1) sR).regs.get .r12 = regs.get .r12 ∧ (runP p (epiL.length + 1) sR).regs.get .r13 = regs.get .r13 ∧
      (runP p (epiL.length + 1) sR).regs.get .r14 = regs.get .r14 ∧ (runP p (epiL.length + 1) sR).regs.get .r15 = regs.get .r15 := by
  have hsv := sav_cells h hR hm hd
  obtain ⟨⟨st, hrip, -, -⟩, ⟨h14, hbx, -, -⟩, -, hw⟩ := hR
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ :=
    epi_run (X := X) (cb := w + BitVec.ofNat 64 2048) (sv := fun j => regs.get (savReg j)) hc st hrip hbx hsv hcan
  have hax : rd sR.mem (sR.regs.get .r14 + BitVec.ofNat 64 0) = k := by rw [h14]; exact crc_word hv hw
  exact ⟨e1, e2, e3, e4.trans hax, e5, e6, e7, e8, e9, e10⟩

end Brownfield.WR

#print axioms Brownfield.WR.sav_cells
#print axioms Brownfield.WR.crc_word
#print axioms Brownfield.WR.wrap_done
