import Q5Bounds.Q5.Lower.Frontend.GenericZFDCGaps
import Q5Bounds.Q5.Lower.Frontend.GenericZFDCLocal

/-! # Tests for lifting a failure through the graph -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical
open Q5Bounds.Q5.Lower.GraphKit

def liftTests : List Test :=
  ambientTest Orders.limitStage :: (witnessTests container ++ dcGapTests)

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical
