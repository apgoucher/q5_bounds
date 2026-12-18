import Q5Bounds.Q5.Lower.Frontend.GenericZFDC
import Q5Bounds.Q5.Lower.GraphChecks
import Q5Bounds.Q5.Lower.GraphOrdersSyntax

/-! # The ground formulas for a good head and cofinally many good heads -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename two three)
open Q5Bounds.Q5.Lower.GraphKit

def dcOrder : HF.Formula 3 :=
  .all (.imp (.mem 0 3) (.imp (Orders.coordinateF 0)
    (ex (andF (rename (three 0 1 1) Checks.formula)
      (rename (three 2 3 0) allForceDC)))))

def goodHead : HF.Formula 1 :=
  andF Orders.limitStage <| ex <| ex <|
    andF (rename (two 0 2) (Orders.setF Orders.carrierF)) <|
    andF (rename (two 1 2) (Orders.setF Orders.edgeF)) dcOrder

def cofinalHeads : HF.Formula 1 :=
  .all (.imp (.mem 0 1) (ex (andF (.mem 1 0)
    (andF (.mem 0 2) (rename (fun _ => 0) goodHead)))))

end Q5Bounds.Frontend.Source.Forcing.Realize
