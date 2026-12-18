import Q5Bounds.Q5.Lower.Verification

noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line

open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Q5.Lower Q5Bounds.Theory

open private LaverWA0.SetArithmetic.noSlots from Q5Bounds.Theory.Arithmetic

def searchF (p : MatrixEval.P) : HF.Formula 1 :=
  ex (andF (VonNeumannArithmetic.number 0) (ex (andF (VonNeumannArithmetic.number 0)
    (SetArithmetic.formula ArithmeticPath.canonical
      LaverWA0.SetArithmetic.noSlots.bind.bind.bind
      (MatrixEval.Limited.compile MatrixEval.Limited.top MatrixEval.registers p)))))

def acceptable : HF.Formula 1 :=
  andF (VonNeumannArithmetic.number 0) (.imp (searchF MatrixEval.reject) .bot)

end Q5Bounds.Frontend.CodeInduction.Line
end
