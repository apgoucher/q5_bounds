import Q5Bounds.Choice.AtomicConstruction
import Q5Bounds.Choice.Dependent

/-! # Dependent choice at each smaller coordinate -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize
open LaverWA0
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice (dcFormula)

def allForceDC : HF.Formula 3 :=
  .all (.imp (.mem 0 1) (atomic.translate dcFormula 0 1 2 Atomic.slots))

end Q5Bounds.Frontend.Source.Forcing.Realize
