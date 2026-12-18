import Q5Bounds.Q5.Lower.Frontend.CodeScreenedDepth

/-! # Depth bound for reading the accepted matrix certificate -/
namespace Q5Bounds.Frontend.CodeInduction.Line

open Q5Bounds.Q5.Lower
open private Q5Bounds.Frontend.CodeInduction.Line.ScreenDepth.cost_eq
  from Q5Bounds.Q5.Lower.Frontend.CodeScreenedDepth

private theorem check_cost : ScreenDepth.cost MatrixEval.check ≤ 2^240 := by
  rw [Q5Bounds.Frontend.CodeInduction.Line.ScreenDepth.cost_eq]
  decide +kernel

theorem check_depth : GraphKit.depth (searchF MatrixEval.check) ≤ 2^250 := by
  have h := check_cost
  have a := ScreenDepth.search_depth MatrixEval.check
  omega

end Q5Bounds.Frontend.CodeInduction.Line
