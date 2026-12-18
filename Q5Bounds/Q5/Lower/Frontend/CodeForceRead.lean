import Q5Bounds.Q5.Lower.Frontend.CodeSafeRow
import Q5Bounds.Q5.Lower.Frontend.CodeScreened

noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line.Ground
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic

open SetArithmetic (rename)

def positive : HF.Formula 8 :=
  rename (fun _ => 1) (searchF MatrixEval.check)

def readout : HF.Formula 8 := .imp response positive

end Q5Bounds.Frontend.CodeInduction.Line.Ground
end
