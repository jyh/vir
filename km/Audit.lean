/-
  Every theorem outside the two s4 files that a results page of s4/ cites (km/cited.py says which), over this tree's compiler
  (s4/RESULTS-S4-MASTER-THEOREMS.md). The line S4-KM can be printed over this tree's compiler only: the one that k7/ pins has no `mop`.
-/
import K5.DeflateInRange
import K7.DeflateRoom
import K7.DeflateTime
import K7.DeflateTurns
import K7.DriverKS
import K7.RoomRun
import K7.RouterAll
import K7.RouterExits
import K7.RouterProved
import K7.RouterR4
import K7.RouterTied
import K7.RouterTiedProved
import K7.RouterX86
import S3.Place3
import S3.ResFree
import VIRDeflate.Bytes
import VIRDeflate.Dynamic

open VIRC

example (q : VIRL2.MOp) (os : List WOpd) (k : WCode) : K7.noCall (.mop q os k) = false := rfl
#eval show Lean.Elab.Command.CommandElabM Unit from do
  IO.println s!"S4-KM the code form {``VIRC.WCode.mop} is in this compiler: {(← Lean.getEnv).contains ``VIRC.WCode.mop}"

#print axioms VIRDeflate.Step.correct_bytes
#print axioms VIRDeflate.Step.correct
#print axioms K5.reach_inv
#print axioms K7.bit_run
#print axioms K7.bit_runs
#print axioms K7.bits0
#print axioms K7.deflate_x86_room
#print axioms K7.others_noCall
#print axioms K7.step_safe
#print axioms K7.deflate_x86_NS
#print axioms K7.cost0
#print axioms K7.deflate_x86_time
#print axioms K7.deflate_x86_turns
#print axioms K7.pays
#print axioms K7.step_cheap_else
#print axioms K7.cheap_run
#print axioms K7.cheap_static
#print axioms K7.tcost_step
#print axioms K7.loop_run_t
#print axioms K7.sim_ite_t
#print axioms K7.sim_step_t
#print axioms K7.safe_run
#print axioms K7.safe_static
#print axioms K7.exit_code_all
#print axioms K7.five_exits
#print axioms K7.router_triple_x86_proved_p
#print axioms K7.router_R4_x86
#print axioms K7.router_x86_tied
#print axioms K7.router_triple_x86_proved_tied_p
#print axioms K7.router_x86
#print axioms S3.s3_refines_lower3
#print axioms S3.resWhy_false
