/- RED CONTROLS for Brownfield/DnVersionsM2.lean (STATUS-vir row 865 step 4; PREDICTIONS-MUSL-M2-VERSIONS). Each applies the
  spec-level versions theorem `dnSpecM2_of_dnSpec1` OUTSIDE its domain, its other premises true: the domain premise (the last
  argument) is the one that fails, ONE error each. VR1 X4 (a forward pointer), VR2 mC (past the clamp; the decision is the
  green `c_back`, so the failing `decide` is the small `false = true`), VR3 D1 (census T1). Written by hand. -/
import Brownfield.DnVersionsM2

namespace Brownfield.DNV.M2.RedV

/-- VR1: X4, space 10 (v1.1.1 returns, every copy inside dest; the pointer points forward). -/
example : DNS.dnSpecM2 mX4 mX4.length 0 10 (DNS.dnBoundM2 0 10) =
    some ((DNS.dnSpec1 mX4 mX4.length 0 10 (DNS.dnBoundM2 0 10)).getD (0, [])) :=
  DNS.dnSpecM2_of_dnSpec1 _ _ _ _ _ _ (by omega) (by decide +kernel) (by decide +kernel)

/-- VR2: mC, space 300 (no pointer, every copy inside dest's 300 cells; the name passes the clamp). -/
example : DNS.dnSpecM2 mC mC.length 0 300 (DNS.dnBoundM2 0 300) =
    some ((DNS.dnSpec1 mC mC.length 0 300 (DNS.dnBoundM2 0 300)).getD (0, [])) :=
  DNS.dnSpecM2_of_dnSpec1 _ _ _ _ _ _ (by omega) (by decide +kernel) (by rw [c_back]; decide)

/-- VR3: D1 (census T1, where v1.1.1 writes past dest), at walkM2_ends' fuel. -/
example : DNS.dnSpecM2 (msgOf DNW.bBD1 (SRW.byteAt DNW.bBD1 DNW.msgD1) DNW.endD1) DNW.endD1 DNW.srcD1 DNW.spaceD1
      (DNS.dnBoundM2 DNW.srcD1 DNW.spaceD1) =
    some ((DNS.dnSpec1 (msgOf DNW.bBD1 (SRW.byteAt DNW.bBD1 DNW.msgD1) DNW.endD1) DNW.endD1 DNW.srcD1 DNW.spaceD1
      (DNS.dnBoundM2 DNW.srcD1 DNW.spaceD1)).getD (0, [])) :=
  DNS.dnSpecM2_of_dnSpec1 _ _ _ _ _ _ (by decide) (by decide +kernel) (by decide +kernel)

end Brownfield.DNV.M2.RedV
