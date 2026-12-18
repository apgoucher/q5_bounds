import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailDepth

/-! The theory checker in the existing marked-path scanner. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction Row.Rejection
open MatrixEval.RejectPath
open private Line.ScreenDepth.cost_eq from Q5Bounds.Q5.Lower.Frontend.CodeScreenedDepth

theorem fits : Trail.Local TheoryCode.bad := by
  rw [Trail.Local, Line.ScreenDepth.cost_eq]
  decide +kernel

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
