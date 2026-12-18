import Q5Bounds.Q5.Lower.Frontend.CodeSearchOrder

/-! # Transitivity of the order on the forcing carrier -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Leaf
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (two Holds)

def transF : HF.Formula 2 :=
  .all (.all (.all (.imp (.mem 0 3) (.imp (.mem 1 3) (.imp (.mem 2 3)
    (.imp (entry 4 0 1) (.imp (entry 4 1 2) (entry 4 0 2))))))))

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Leaf
end
