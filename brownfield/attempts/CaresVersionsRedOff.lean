/-
  STATUS-vir row 709 step 6, S6e (PREDICTIONS-CARES-VERSIONS): the VERSION THEOREM for c-ares CVE-2016-5180 at L2. For a name
  OFF THE BUG, each version sizes its buffer and writes into it with the SAME post: p1 (1.11.0) counts cntK and its writer runs
  in a room of exactly that count (S6d's bound, |(enc s).1| ≤ cntK); p2 (1.12.0) sizes z + 2 and its writer runs in that room.
  Composed from S6a (cares_size_value), S6b (cares_count_value), S6c (cares_p1_value_tight), step 4 (cares_fixed_value) and
  S6d (cares_rel). The L2 composition is by statement: the caller's allocation is not a term here.
-/
import Brownfield.GreenCaresRel
import Brownfield.GreenCaresP1VT
import Brownfield.GreenCaresSizeV

namespace Brownfield.CV
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ)
open Brownfield.SU (PostV bsR put)
open Brownfield.SR (byteF)
open Brownfield.CS (lab encW enc retC bv32 eCaresFixed cares_fixed_value)
open Brownfield.CK (cntK eCount PostK cares_count_value)
open Brownfield.CP (eCares labsLt cares_p1_value_tight)
open Brownfield.CZ (eSize PostZ cares_size_value)
open Brownfield.CR (escEnd endsEscW endsEscL cares_rel)

/-- S6e: off the bug, both versions size and write with ONE post (the bytes `enc` writes, and its return). -/
theorem cares_versions (q0 name z : Int) (Ln : Nat) (fq fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) (hzero : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hK : cntK name fn z < 2 ^ 31) (hlab : labsLt (2 ^ 31) (bsR name fn z 0)) (hz63 : z < 2 ^ 63)
    (hoff : ¬ endsEscL (bsR name fn z 0)) :
    (Triple (RegionAt name Ln fn) (eCount name) (PostK name Ln fn (BitVec.ofNat 32 (cntK name fn z))) ∧
     Triple (RegionAt name Ln fn ∗ RegionAt q0 (cntK name fn z) fq) (eCares q0 name)
       (PostV name q0 Ln (cntK name fn z) fn (bv32 (retC (enc (bsR name fn z 0)))) (put q0 (enc (bsR name fn z 0)).1 fq))) ∧
    (Triple (RegionAt name Ln fn) (eSize name) (PostZ name Ln fn (BitVec.ofInt 64 (z + 2))) ∧
     Triple (RegionAt name Ln fn ∗ RegionAt q0 (z + 2).toNat fq) (eCaresFixed q0 name)
       (PostV name q0 Ln (z + 2).toNat fn (bv32 (retC (enc (bsR name fn z 0)))) (put q0 (enc (bsR name fn z 0)).1 fq))) := by
  refine ⟨⟨cares_count_value name z Ln fn hz0 hzL hzero hnz hK,
           cares_p1_value_tight q0 name z (cntK name fn z) Ln fq fn hz0 hzL hzero hnz hlab ?_⟩,
          ⟨cares_size_value name z Ln fn hz0 hzL hzero hnz hz63,
           cares_fixed_value q0 name z (z + 2).toNat Ln fq fn hz0 hzL hzero hnz ?_ ?_⟩⟩
  · clear hoff; have h := cares_rel name fn z hoff
    omega
  · exact Int.lt_trans hz63 (by decide)
  · omega

/-- The closed instance OFF the bug: the name "a" (bytes 97, 0), z = 1, the output region at 64. -/
def bA : List Int := [97, 0]

theorem bsR_A : bsR 0 (byteF bA) 1 0 = [97] := by decide

/-- At "a" the room is tight: p1 counts 3 and the writer writes 3 bytes (a length byte, 'a', the root). -/
example : cntK 0 (byteF bA) 1 = 3 ∧ enc [97] = ([1, 97, 0], true) := ⟨by decide, by simp [enc, encW, lab]⟩

example := cares_versions 64 0 1 bA.length (fun _ => 0) (byteF bA) (by decide) (by decide) (by decide)
  (fun j h0 h2 => by
    have hj : j = 0 := by omega
    subst hj; decide)
  (by decide) (by rw [bsR_A]; simp [labsLt, lab]) (by decide)
  (by rw [bsR_A]; simp [endsEscL, endsEscW, lab, escEnd])

#print axioms cares_versions

end Brownfield.CV
