import Q5Bounds.Q5.Lower.Frontend.GenericZFDCFailure
import Q5Bounds.Q5.Lower.GraphChecks
import Q5Bounds.Q5.Lower.GraphOrdersSyntax

/-! # A condition and bounded names witnessing failure -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename two three)
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Q5.Lower.GraphKit

def container : HF.Formula 2 :=
  ex <| ex <| andF (rename (two 0 3) (Orders.setF Orders.carrierF)) <|
    andF (rename (two 1 3) (Orders.setF Orders.edgeF)) <|
      ex <| ex <| ex <| ex <| ex <|
      andF (.mem 3 7) <| andF (.mem 4 7) <| andF (.mem 2 8) <| andF (.mem 0 5) <|
      andF (rename (three 1 2 2) Checks.formula)
        (atomic.translate failure 0 5 6 (three 3 4 1))

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical
