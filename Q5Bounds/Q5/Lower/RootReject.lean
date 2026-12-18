import Q5Bounds.Q5.Lower.RootBounded
import Q5Bounds.Q5.Lower.SubstUnaryRecover

/-! Combine the proof and numerical grammar tests. -/

namespace Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.Numeric

open RejectPath

def combined : P := .either Unary.full bad

theorem combined_safe : Rejector ZFCsuperhuge combined := Unary.full_safe.either safe

theorem combined_depth : Q5Bounds.Frontend.Uniform.testDepth combined = 42 := by
  rw [combined,Q5Bounds.Frontend.Uniform.testDepth,Unary.full_depth,depth]
  rfl

end Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.Numeric
