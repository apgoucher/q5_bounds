import Q5Bounds.Q5.Lower.SubstUnaryReject
import Q5Bounds.Q5.Lower.TheoryReject

/-! Combine unary rejection checks with the test for theory axioms. -/

namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Unary

def full : P := .either combined (report TheoryCode.bad)

theorem full_safe : Rejector ZFCsuperhuge full :=
  combined_safe.either (rejector TheoryCode.safe)

theorem full_depth : Q5Bounds.Frontend.Uniform.testDepth full = 42 := by
  rw [full,Q5Bounds.Frontend.Uniform.testDepth,combined_depth]
  rfl

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Unary
