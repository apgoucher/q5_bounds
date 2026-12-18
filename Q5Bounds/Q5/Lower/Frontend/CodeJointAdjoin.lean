import Q5Bounds.Q5.Lower.Frontend.CodeJointAdjoinLogic
import Q5Bounds.Q5.Lower.Frontend.CodeJointLive

/-! # Forced adjunction at every operation site -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open LaverWA0
open Force

theorem adjoinAt (Ω : List (HF.Formula 1)) :
    AtEach (site Ω) progressSite adjoinF (24*T) := by
  apply Adjoin.derive
  intro n Γ w W κ L b M g p c t A data pr un lg lp rows
  exact Live.adjoin data pr un lg lp rows.zero rows.pair rows.adjoin

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end
