import Q5Bounds.Theory.VonNeumannArithmetic

noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line.Ground

open LaverWA0

open VonNeumannArithmetic (ex andF)

def numExists {r : Nat} (b : HF.Formula (r+1)) : HF.Formula r :=
  ex (andF (VonNeumannArithmetic.number 0) b)

end Q5Bounds.Frontend.CodeInduction.Line.Ground
end
