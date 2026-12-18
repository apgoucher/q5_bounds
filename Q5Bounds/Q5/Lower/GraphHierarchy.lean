import Q5Bounds.Q5.Lower.GraphExistence
import Q5Bounds.Q5.Lower.GraphRegion

namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0 VonNeumannArithmetic

def functionTests (φ : HF.Formula 2) : List Test :=
  [failureTest (.imp φ .bot),ambientTest φ]

def singleFormula : HF.Formula 2 := doubleton 1 1 0

/-- R and L are graph formulas for the rank function and x ↦ V_rank(x).
All tests are specified in advance of the model. -/
def hierarchyTests (R L : HF.Formula 2) : List Test :=
  levelTests ++ functionTests R ++ functionTests L ++ functionTests singleFormula

end Q5Bounds.Q5.Lower.GraphKit
