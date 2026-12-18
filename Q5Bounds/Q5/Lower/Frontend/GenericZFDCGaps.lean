import Q5Bounds.Q5.Lower.Frontend.GenericZFDCFormula

/-! # The stage formula and its reflection tests -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Q5.Lower.GraphKit

def dcStage : HF.Formula 1 := andF Orders.both (andF goodHead cofinalHeads)

def dcGapTests : List Test := gapTests dcStage ++
  ambientTest (boundedStage goodHead) :: (Orders.regularTests ++ stageTests)

end Q5Bounds.Frontend.Source.Forcing.Realize
