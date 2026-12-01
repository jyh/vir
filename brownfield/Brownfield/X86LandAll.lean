/-
  STATUS-vir row 527 (PREDICTIONS-TARGET-LANDALL): `land` (C `&&`, row 518) for EVERY int32 a and b, end to end from the
  concrete machine state `cpuU`. The byte count is taken apart by structure (`bytes_allCode`, X86Size.lean), never by a defeq
  over the 913-element size list (RESULTS-TARGET-LAND):
  - `tbl_l`: the table is the same at every a and b, by `simp only` over the lowering's equations. a and b occur only in
    main's two int constants, and the table is written only from the closed dispatcher body.
  - So the context's ilen, fix flags, table length and chk agree with the context at a = b = 0, and every size moves there
    (`S3.bytes_ilen`, `S3.gsz_congr`).
  - Main's own code is the only open arithmetic: its size list by `rfl` at free a and b, written by tools/gen_sizes3.py from
    the probe's log (attempts/LandAllProbe.lean, bf-083).
  - The rest is closed, by one `decide`.
  The layout, the general lemmas and the witness are row 521's, unchanged. The red came first: attempts/LandAllMut.lean.
-/
import Brownfield.X86Witness
import Brownfield.X86Size

namespace Brownfield
open VIRC VIRL1 VIRL2

/-- land's lowering at (a, b): the context and the program, on ilen15 and base0. -/
def Cl (a b : Int) : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1 base0
def Pl (a b : Int) : X86.Program := S3.lower3u ilen15 (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1 base0

/-- **tbl_l.** land's table is the same at every a and b. -/
theorem tbl_l (a b : Int) : (lower2T [] (eL a b) []).2 = (lower2T [] (eL 0 0) []).2 := by
  simp only [eL, tl_land_nd, tyT, tyA, tyL, lower2T, lower2A, lower2L, opCode]

theorem ilen_l (a b : Int) : (Cl a b).ilen = (Cl 0 0).ilen := rfl
theorem chk_l (a b : Int) : (Cl a b).chk = (Cl 0 0).chk := rfl

theorem tblLen_l (a b : Int) : (Cl a b).tblLen = (Cl 0 0).tblLen := by
  show (lower2T [] (eL a b) []).2.length = (lower2T [] (eL 0 0) []).2.length
  rw [tbl_l a b]

theorem fix_l (a b : Int) : (Cl a b).fix = (Cl 0 0).fix := by
  show (fun i : Nat => (((lower2T [] (eL a b) []).2)[i]?.map (fun x : Bool × WCode => x.1)).getD false) =
    (fun i : Nat => (((lower2T [] (eL 0 0) []).2)[i]?.map (fun x : Bool × WCode => x.1)).getD false)
  rw [tbl_l a b]

/-- main's code sizes at free a and b, in the context at a = b = 0. Written by tools/gen_sizes3.py from bf-083's log. -/
theorem sizesMain_l (a b : Int) :
    (S3.gen (Cl 0 0) 0 (lower2T [] (eL a b) []).1).map (S3.AI.size (Cl 0 0)) =
    [
      15, 15, 15, 15, 15, 15, 15, 15, 15, 6, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 6, 15, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 6, 15, 15, 15, 15, 6, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15,
      15, 15, 15, 15, 15, 5, 5] := rfl

theorem gszMain_l (a b : Int) : S3.gsz (Cl 0 0) (lower2T [] (eL a b) []).1 = 949 := by
  rw [← S3.bytes_gen (Cl 0 0) _ 0]
  unfold S3.bytes
  rw [sizesMain_l a b]
  decide

/-- The closed rest: the four fixed pieces, main's sum and the table's `gsz`, all at a = b = 0. -/
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem rest_l : S3.bytes (Cl 0 0) (S3.entryStub 0) + S3.bytes (Cl 0 0) (S3.exitCode S3.stFault) +
    S3.bytes (Cl 0 0) (S3.exitCode S3.stOvf) + S3.bytes (Cl 0 0) (S3.exitCode S3.stRes) + 949 +
    ((lower2T [] (eL 0 0) []).2.map fun p => S3.gsz (Cl 0 0) p.2).sum = 13280 := by
  decide

/-- **bytes_l.** land's whole code size at every a and b: the closed rest, through the structure. -/
theorem bytes_l (a b : Int) :
    S3.bytes (Cl a b) (S3.allCode (Cl a b) (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1) = 13280 := by
  have ht : ((lower2T [] (eL a b) []).2.map fun p => S3.gsz (Cl a b) p.2) =
      (lower2T [] (eL 0 0) []).2.map fun p => S3.gsz (Cl 0 0) p.2 := by
    rw [tbl_l a b]
    exact List.map_congr_left fun p _ => S3.gsz_congr (ilen_l a b) (fix_l a b) (tblLen_l a b) (chk_l a b) p.2
  rw [bytes_allCode, S3.bytes_ilen (ilen_l a b) (S3.entryStub 0), S3.bytes_ilen (ilen_l a b) (S3.exitCode S3.stFault),
    S3.bytes_ilen (ilen_l a b) (S3.exitCode S3.stOvf), S3.bytes_ilen (ilen_l a b) (S3.exitCode S3.stRes),
    S3.gsz_congr (ilen_l a b) (fix_l a b) (tblLen_l a b) (chk_l a b) (lower2T [] (eL a b) []).1, gszMain_l a b, ht]
  exact rest_l

theorem needMain_l (a b : Int) : S3.needW (lower2T [] (eL a b) []).1 = 8 := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem needTbl0 : ∀ x ∈ (lower2T [] (eL 0 0) []).2, S3.needW x.2 ≤ layU.bufN := by decide

theorem needTbl_l (a b : Int) : ∀ x ∈ (lower2T [] (eL a b) []).2, S3.needW x.2 ≤ layU.bufN := by
  rw [tbl_l a b]
  exact needTbl0

theorem stubBytes_l (a b : Int) : S3.bytes (Cl a b) (S3.stubHead (Cl a b)) = 35 := rfl

/-- hcanon for land, from the general `hcanon_base0`: the code fits far below 2^47. -/
theorem hcanon_l (a b : Int) : ∀ x i, (Pl a b).at? x = some i → X86.canonical x = true :=
  hcanon_base0 ilen15 _ _ (by
    show 0x400000 + S3.bytes (Cl a b) (S3.allCode (Cl a b) (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1) < 2 ^ 47
    rw [bytes_l]
    decide)

/-- **land_x86_concrete.** For every int32 a and b: `land_x86_proved'` on `layU`, ilen15 and base0, keeping only the caller's
state and the source run. -/
theorem land_x86_concrete (a b : Int) (ha1 : -2147483648 ≤ a) (ha2 : a < 2147483648) (hb1 : -2147483648 ≤ b)
    (hb2 : b < 2147483648) {lay : Int → W} {m : WMem} {s : X86.Cpu}
    (hD : S3.DriverCall layU [] m s) (hrip : s.rip = base0)
    {aR : Atom₂} {σ' : Store} {w : Atom₂}
    (hs : Steps₂ (eL a b, Store.empty) (.ret aR, σ')) (hev : Atom.eval aR = some w) :
    w = .const (.bits .w32 (BitVec.ofNat Width.w32.n (if 0 < a ∧ 0 < b then 1 else 0))) ∧ ∃ mm,
      (∃ W', S3.R3 (Cl a b) (Pl a b) layU W' (X86.runP (Pl a b) mm s) ∧
        ((∃ ws m', W' = (.done ws, m') ∧ VRel (lower2T [] (eL a b) []).2 lay σ' b32T (valOf w) ws) ∨ W'.1 = .ovf)) ∨
      (∃ j Wr, WN (lower2T [] (eL a b) []).2 j (.run (lower2T [] (eL a b) []).1 [] [], m) Wr ∧
        S3.ResWhy layU Wr.1 ∧ S3.ResExit layU (X86.runP (Pl a b) mm s)) :=
  land_x86_proved' a b ha1 ha2 hb1 hb2 (lay := lay) (m := m) (ilen := ilen15) (base := base0) (C := Cl a b)
    (P := Pl a b) (L := layU) rfl rfl (fun _ => (by decide : 1 ≤ 15)) (by rw [bytes_l]; decide)
    (by rw [needMain_l]; decide) (needTbl_l a b) layU_ok (hcanon_l a b) retc (by rw [stubBytes_l]; decide) hD hrip hs hev

/-- **land_x86_run.** `land_x86_concrete` at the witness `cpuU`: only a's and b's int32 ranges and the source run remain. -/
theorem land_x86_run (a b : Int) (ha1 : -2147483648 ≤ a) (ha2 : a < 2147483648) (hb1 : -2147483648 ≤ b)
    (hb2 : b < 2147483648) {lay : Int → W} {m : WMem}
    {aR : Atom₂} {σ' : Store} {w : Atom₂}
    (hs : Steps₂ (eL a b, Store.empty) (.ret aR, σ')) (hev : Atom.eval aR = some w) :
    w = .const (.bits .w32 (BitVec.ofNat Width.w32.n (if 0 < a ∧ 0 < b then 1 else 0))) ∧ ∃ mm,
      (∃ W', S3.R3 (Cl a b) (Pl a b) layU W' (X86.runP (Pl a b) mm cpuU) ∧
        ((∃ ws m', W' = (.done ws, m') ∧ VRel (lower2T [] (eL a b) []).2 lay σ' b32T (valOf w) ws) ∨ W'.1 = .ovf)) ∨
      (∃ j Wr, WN (lower2T [] (eL a b) []).2 j (.run (lower2T [] (eL a b) []).1 [] [], m) Wr ∧
        S3.ResWhy layU Wr.1 ∧ S3.ResExit layU (X86.runP (Pl a b) mm cpuU)) :=
  land_x86_concrete a b ha1 ha2 hb1 hb2 (lay := lay) (driverCall_u m) rip_u hs hev

end Brownfield

#check @Brownfield.land_x86_concrete
#check @Brownfield.land_x86_run
#print axioms Brownfield.tbl_l
#print axioms Brownfield.sizesMain_l
#print axioms Brownfield.rest_l
#print axioms Brownfield.bytes_l
#print axioms Brownfield.needTbl_l
#print axioms Brownfield.hcanon_l
#print axioms Brownfield.land_x86_concrete
#print axioms Brownfield.land_x86_run
