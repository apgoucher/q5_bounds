import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionListedTransfer
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedRead

/-! The listing field of the Collection comparison at the funded size. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Force (Pf T)
open Prepared.Bearing.HeadSite (expanded)
variable {Ω : List (HF.Formula 1)}

theorem listedFrom (run : Measure.Pinned.Signed.Calc.PointTransfer) (paid : Payment Ω)
    (boxes : WithScope Ω) {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    {W M A S} (a : Domain Γ α W M A S) {U} (u : Universe Γ α U W M)
    {L V} (v : Universe Γ (middle α L) V W M) : Pf Γ (entry (α 5) U V) (60*T) := by
  refine Listed.result paid ?_ boxes e a u v
  intro m Δ q H B F b σ τ lo links
  exact b.readingFrom run Listed.clause 0 (by decide) (by decide) lo links

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
