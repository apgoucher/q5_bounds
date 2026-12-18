import Q5Bounds.Q5.Lower.RootReject
import Q5Bounds.Q5.Lower.RootLink
import Q5Bounds.Q5.Lower.RootMatch

/-! # The arithmetic rejection test on standard inputs

A genuine proof and its bounded matrix pass both the structural tests
and the comparison with the translated conclusion.
-/
namespace Q5Bounds.Q5.Lower.MatrixEval
open LaverWA0
open RejectRoot.Numeric
open Q5Bounds.Frontend.Uniform (testDepth)

def compareRoot : P :=
  link ArithmeticPath.canonical (mismatch ArithmeticPath.canonical)

def reject : P := .either combined compareRoot

theorem compares : Detects ArithmeticPath.canonical (mismatch ArithmeticPath.canonical) :=
  fun ρ => mismatch_iff _ ρ

theorem compareRoot_safe : Rejector ZFCsuperhuge compareRoot := safe_link compares

theorem compareRoot_depth : testDepth compareRoot = 34 := by
  rw [compareRoot,link_depth,mismatch_depth]
  rfl

theorem reject_safe : Rejector ZFCsuperhuge reject := combined_safe.either compareRoot_safe

theorem reject_depth : testDepth reject = 42 := by
  rw [reject,testDepth,combined_depth,compareRoot_depth]
  rfl

end Q5Bounds.Q5.Lower.MatrixEval
