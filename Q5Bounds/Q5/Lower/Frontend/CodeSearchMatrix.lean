import Q5Bounds.Q5.Lower.Frontend.CodeScreened
import Q5Bounds.Q5.Lower.Frontend.CodeSearchBody

noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0

open private LaverWA0.SetArithmetic.noSlots from Q5Bounds.Theory.Arithmetic

def matrix : HF.Formula 3 :=
  SetArithmetic.formula ArithmeticPath.canonical LaverWA0.SetArithmetic.noSlots.bind.bind.bind
    (MatrixEval.Limited.compile MatrixEval.Limited.top MatrixEval.registers MatrixEval.check)

private theorem searchShape : Line.searchF MatrixEval.check =
    Line.Ground.numExists (Line.Ground.numExists matrix) := by
  unfold Line.searchF Line.Ground.numExists matrix
  rfl

end Q5Bounds.Frontend.CodeInduction.ForcedFinish
end
