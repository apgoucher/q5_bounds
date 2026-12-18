import Q5Bounds.Q5.Lower.Frontend.ForcingChoiceTest

/-! # The bounded Separation instances used for forced Choice -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Selector
open LaverWA0
open Q5Bounds.Q5.Lower.GraphKit (depth depth_and depth_ex depth_rename)

/-- Possible indices have parameters X, p, S, σ, carrier and order. -/
def indexF : HF.Formula 7 := possibleF 5 6 4 3 2 1 0

theorem indexDepth : depth indexF ≤ 160 := by
  simp only [indexF,possibleF,hitF,depth_and,depth_ex,depth_rename,depth]
  decide +kernel

end Q5Bounds.Frontend.Source.Forcing.Realize.Selector
end
