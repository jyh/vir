import KM
theorem control_sorry : False := sorry
#print axioms control_sorry
-- THE IMPORTED CONTROL (term 3 of the axiom TRIPLE, harness/axiom_gate.py): an imported core constant, read from its olean
-- table, must print [Lean.trustCompiler]. The in-file control_sorry above tests the printer only.
#print axioms Lean.reduceBool
