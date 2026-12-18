import Q5Bounds.Choice.AtomicConstruction
import Q5Bounds.Choice.Dependent
import Q5Bounds.Q5.Lower.GraphExistence

/-! # The six atomic forcing tests -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice (seqFormula solution)
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Q5.Lower.GraphKit

def forceTest {n} (φ : HF.Formula n) : Test :=
  ambientTest (atomic.translate φ 0 1 2 Atomic.slots)

def moveTests : List Test :=
  [forceTest (.eq 0 1 : HF.Formula 2),
   forceTest (.imp (.eq 0 1) .bot : HF.Formula 2),
   forceTest (.mem 0 1 : HF.Formula 2),
   forceTest (entry 0 1 2 : HF.Formula 3),
   forceTest (seqFormula 0 1 2 : HF.Formula 3),
   forceTest (.imp solution .bot)]

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical
