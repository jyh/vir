import VIRDeflate.Bytes
/-
  RED CONTROL for row 680's W6 (probes/BytesWit.lean): the same application with the input given as an `Array Nat`, not a
  `ByteArray`. A premise-free theorem has no premise to falsify, so the red shows only that the witness is elaborated against
  the theorem's own binder types. Predicted: EXIT=1, exactly 1 error, at the argument `(#[1, 2, 3] : Array Nat)`.
-/
namespace VIRDeflate.Step
open VIRL1 VIRL2

def wCBred := correct_bytes (#[1, 2, 3] : Array Nat) 0 false 0

end VIRDeflate.Step
#print axioms VIRDeflate.Step.wCBred
