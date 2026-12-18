import Q5Bounds.Q5.Lower.Frontend.GenericZFDCStage
import Q5Bounds.Q5.Lower.UniformBound

/-! # The raw proof furnished by uniform reflection -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical
open Q5Bounds.Q5.Lower
open LaverWA0.NumericalEndpoint (translate)

abbrev Script (R : Fixed.Check) := Fixed.Proof (Fixed.setup requests) (translate R)

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical
