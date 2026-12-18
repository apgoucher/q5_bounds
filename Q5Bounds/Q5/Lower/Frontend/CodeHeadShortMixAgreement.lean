import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortState
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortReach
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginActive

/-! # Required agreement in the projected history mix -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.MixedHistory.Projected
open Q5Bounds.Q5.Lower
open LaverWA0
open GraphKit.Orders (coordinateF)
open Force (Pf)
open Prepared.Bearing.HeadSite.Five.Mixing (Stage Active)

def AgreementAt (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    {θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z},
    State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z →
      ∀ g τ b, Stage Γ g (α 11) M → Pf Γ (.mem τ (α 11)) 0 → Pf Γ (coordinateF τ) 0 →
        Pf Γ (Order.Compose.test g z τ b) 0 →
        ∀ j c c' q x q' x', Active Γ g C (α 14) θ E τ b j c q x →
          Active Γ g C (α 14) θ E τ b j c' q' x' → Pf Γ (.eq c c') (limit+2^242)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.MixedHistory.Projected
end
