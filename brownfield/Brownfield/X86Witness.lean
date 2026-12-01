/-
  STATUS-vir row 521, step 4 (PREDICTIONS-TARGET-B8): the calling contract on `layU` is SATISFIABLE. `cpuU` is a machine state
  in which the driver has called the code: r14, rbx, r12 and rsp hold BUF, CB, env0 and rsp0; [rsp0] holds the return address;
  CB's words at +16 and +24 hold envLo and stkLo; rip is the code base. `driverCall_u` proves `DriverCall layU [] m cpuU` for
  every S2 memory m, so `u32_add_x86_concrete` is not vacuous in hD or hrip. `u32_add_x86_run` is that theorem at `cpuU`.
  The red came first: attempts/WitnessMut.lean (ret0 written one word too high).
-/
import Brownfield.X86Concrete

namespace Brownfield
open VIRC VIRL1 VIRL2

/-- The driver's three memory words: the return address at rsp0, envLo at CB + 16, stkLo at CB + 24. -/
def memU : X86.Mem :=
  ((X86.Mem.empty.writeN layU.rsp0 layU.ret0 8).writeN (layU.cb + 16) layU.envLo 8).writeN (layU.cb + 24) layU.stkLo 8

/-- The machine at the driver's call into the code base. -/
def cpuU : X86.Cpu :=
  { regs := { r14 := layU.buf, rbx := layU.cb, r12 := layU.env0, rsp := layU.rsp0 }, rip := base0, mem := memU }

theorem driverCall_u (m : WMem) : S3.DriverCall layU [] m cpuU where
  stopped := by decide
  r14 := rfl
  rbx := rfl
  r12 := rfl
  rsp := rfl
  ret := by decide
  cb16 := by decide
  cb24 := by decide
  rep := by
    intro a h
    exact False.elim h
  words := by
    intro j h
    exact absurd h (Nat.not_lt_zero j)
  hi := by decide
  stk := by decide

theorem rip_u : cpuU.rip = base0 := rfl

/-- **u32_add_x86_run.** `u32_add_x86_concrete` at the witness `cpuU`: for every a in range and every finishing source run, the
answer is C's `a + 1u`, and the x86 machine started at `cpuU` reaches DONE with a result related to it, or OVF, or a declared RES
exit. Only a's range and the source run remain. -/
theorem u32_add_x86_run (a : Int) (ha : inRange a = true) {lay : Int → W} {m : WMem}
    {aR : Atom₂} {σ' : Store} {w : Atom₂}
    (hs : Steps₂ (eU a, Store.empty) (.ret aR, σ')) (hev : Atom.eval aR = some w) :
    w = .const (.bits .w32 (BitVec.ofInt 32 a + 1 : BitVec 32)) ∧ ∃ mm,
      (∃ W', S3.R3 (Cu a) (Pu a) layU W' (X86.runP (Pu a) mm cpuU) ∧
        ((∃ ws m', W' = (.done ws, m') ∧ VRel (lower2T [] (eU a) []).2 lay σ' b32T (valOf w) ws) ∨ W'.1 = .ovf)) ∨
      (∃ j Wr, WN (lower2T [] (eU a) []).2 j (.run (lower2T [] (eU a) []).1 [] [], m) Wr ∧
        S3.ResWhy layU Wr.1 ∧ S3.ResExit layU (X86.runP (Pu a) mm cpuU)) :=
  u32_add_x86_concrete a ha (lay := lay) (driverCall_u m) rip_u hs hev

end Brownfield

#check @Brownfield.u32_add_x86_run
#print axioms Brownfield.driverCall_u
#print axioms Brownfield.u32_add_x86_run
