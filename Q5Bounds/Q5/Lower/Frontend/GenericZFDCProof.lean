import Q5Bounds.Q5.Lower.Frontend.GenericZFDCLift
import Q5Bounds.Q5.Lower.Frontend.GenericZFDCPush

/-! # The forcing, order and lift tests -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical
open Q5Bounds.Q5.Lower.GraphKit

def requirements := moveTests ++ Orders.tests ++ liftTests

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical
