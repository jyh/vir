/- Row 686 (O95, k5): the RED control for probes/DeflateNoOvfWit.lean: the same application at outmax 2^32, outside the premise
   `om < 2 ^ 32` that deflate_refines_noovf and both of its loaded premises' sources ask. Expected: THREE errors, one at each
   of those three `decide`s, all in `wDRred`. -/
import K5.DeflateLoaded

namespace K5.W686R
open VIRL1 VIRL2 VIRC VIRDeflate VIRDeflate.Step K5

def bS : Array Nat := #[1, 0, 0, 255, 255]

theorem bS_bytes : ∀ x ∈ bS, x < 256 := by
  intro x hx
  simp [bS] at hx
  omega

def wDRred := deflate_refines_noovf (b := bS) (om := 2 ^ 32) (lit := false) (p := 0) bS_bytes (by decide) (by decide) 0 _ rfl
  (deflate_noovf_loaded (b := bS) (om := 2 ^ 32) (lit := false) (p := 0) bS_bytes (by decide) (by decide) (by decide)
    (by decide) 0 _ rfl).1
  (deflate_noovf_loaded (b := bS) (om := 2 ^ 32) (lit := false) (p := 0) bS_bytes (by decide) (by decide) (by decide)
    (by decide) 0 _ rfl).2.1

end K5.W686R

#print axioms K5.W686R.wDRred
