import Q5Bounds.Q5.Lower.GraphStage

/-! # A separate check of the bounded certificate formula -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical
open LaverWA0 Q5Bounds.Q5.Lower.GraphKit

theorem caseDepth : depth stageCase ≤ 500 := by decide +kernel

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical
