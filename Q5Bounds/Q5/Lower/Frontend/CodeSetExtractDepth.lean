import Q5Bounds.Q5.Lower.Frontend.CodeSetSearchDepth

/-! # Rank cost of a single numerical witness with one or two parameters -/
namespace Q5Bounds.Frontend.SetProof.Search
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth depth_ex depth_and depth_rename)
open private numBound forceDepth checkedBound numDepth orderDepth
  from Q5Bounds.Q5.Lower.Frontend.CodeSetSearchDepth

variable {n : Nat} {u : HF.Formula 3}

theorem stepDepth (p : HF.Formula (n+1)) : depth (someNat p) ≤ depth p + 1010 := by
  have := numDepth (0 : Fin (n+1))
  rw [someNat,depth_ex,depth_and]
  omega

end Q5Bounds.Frontend.SetProof.Search
