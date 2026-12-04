/- Row 689 (O95, k5): WHY k5/mutants/DeflateRunWitRed.lean's one error fires. Its message is a pretty-printer heartbeat timeout,
   so the log alone cannot say whether the kernel decide returned false or ran out. Here the same `decide +kernel`, on the
   red's block, proves the NEGATION: DEFLATE's run does not accept bytes 1 0 0 255 254 with empty output. A green build of
   this file says the red's error is the claim's falsity, at the same evaluation cost as the witness's green decide. -/
import K5.DeflateLoaded

namespace K5.W689W

def bS : Array Nat := #[1, 0, 0, 255, 254]

theorem bS_not_spec : (VIRDeflate.run false bS 0).toOption ≠ some #[] := by decide +kernel

end K5.W689W

#print axioms K5.W689W.bS_not_spec
