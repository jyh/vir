import VIRDeflate.Bytes
/-
  STATUS row 680, family W6 (row 675's zero-check: `safety_bytes` and `correct_bytes` were applied nowhere).
  Both are PREMISE-FREE (no hypothesis binder), so neither can be vacuous; what was missing is a closed application. Each is
  applied here at one concrete input (three bytes, no history, literal flag off, base 0), every argument given, nothing assumed.
-/
namespace VIRDeflate.Step
open VIRL1 VIRL2

/-- The input: three bytes. -/
def bs3 : ByteArray := ⟨#[1, 2, 3]⟩

/-- `safety_bytes`, its bound function's specification applied at `bs3`. -/
def wSB := (Classical.choose_spec safety_bytes) bs3 0 false 0

/-- `correct_bytes` applied at `bs3`. -/
def wCB := correct_bytes bs3 0 false 0

end VIRDeflate.Step
#print axioms VIRDeflate.Step.wSB
#print axioms VIRDeflate.Step.wCB
