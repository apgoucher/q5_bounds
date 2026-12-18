import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailScanner
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableOutput
import Q5Bounds.Q5.Lower.Frontend.CodeSetSearchDepth

/-! # The positive half of the uniform numerical request -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (testTerms testFormulas one row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small initial start done)
open Row.Rejection.Probe.Calc (Tree)
open Strong (Pf pad carry ap get)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {X x r y w L l c M Z a i h b T D U v s j B : Fin n}

def positive (X : Fin n) := rename (fun _ => X) (Line.searchF MatrixEval.check)

theorem positiveMap (g : Fin n → Fin m) :
    rename g (positive X) = positive (g X) := by
  rw [positive,Line.rename_comp]
  rfl

theorem positiveDepth (X : Fin n) : depth (positive X) ≤ 2^245 := by
  rw [positive,depth_rename]
  have a := Search.positiveCost
  apply (Line.ScreenDepth.search_depth MatrixEval.check).trans
  omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
