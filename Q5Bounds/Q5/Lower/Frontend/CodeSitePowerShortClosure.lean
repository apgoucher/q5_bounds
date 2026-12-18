import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortAgreement
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortConsistent
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortKeys
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMixMeeting

/-! # Closure of the projected history mix

The very same construction provides a new move on a short history
and the final lower bound on a full history. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish

namespace MixedHistory.Projected
variable {Ω : List (HF.Formula 1)}

theorem consistent : Consistent Ω := by
  have steps : StepAtAll Ω := by
    intro n Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z g
      h top old rank
    exact stepFromAgreement agreementAt h top old rank
  intro n Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z h old rank
  exact consistentOfSteps steps h old rank

theorem closure (paid : ∀ r ∈ allFees, closedAtInput r.sentence ∈ Ω) : HistoryClosure Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D U B T h names
  exact history paid consistent coversAll h names

theorem short (paid : ∀ r ∈ allFees, closedAtInput r.sentence ∈ Ω) : ShortClosure Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D U B T h names
  exact HistoryClosure.short (closure paid) h names

end MixedHistory.Projected
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
