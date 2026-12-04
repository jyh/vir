/- Row 686 (O95, k5): a CLOSED witness for `deflate_refines_noovf`, a root of the RESULTS-12..18 list
   (compiler/HEADLINE-APPS-RESULTS-2026-12-03.md). At the empty stored block (bytes 1 0 0 255 255), outmax 0, base 0, read at
   k = 0 (the initial store): its size premises are decided, and its layout and memory premises are the loaded ones
   `deflate_noovf_loaded` gives at that store. LIMIT: read at k = 0; the conclusion is the ∀ over runs, not one run read. -/
import K5.DeflateLoaded

namespace K5.W686
open VIRL1 VIRL2 VIRC VIRDeflate VIRDeflate.Step K5

/-- One final STORED block of length 0. -/
def bS : Array Nat := #[1, 0, 0, 255, 255]

theorem bS_bytes : ∀ x ∈ bS, x < 256 := by
  intro x hx
  simp [bS] at hx
  omega

/-- **deflate_refines_noovf, closed:** at bS, k = 0, every premise proved. -/
def wDR := deflate_refines_noovf (b := bS) (om := 0) (lit := false) (p := 0) bS_bytes (by decide) (by decide) 0 _ rfl
  (deflate_noovf_loaded (b := bS) (om := 0) (lit := false) (p := 0) bS_bytes (by decide) (by decide) (by decide) (by decide)
    0 _ rfl).1
  (deflate_noovf_loaded (b := bS) (om := 0) (lit := false) (p := 0) bS_bytes (by decide) (by decide) (by decide) (by decide)
    0 _ rfl).2.1

end K5.W686

#print axioms K5.W686.wDR
