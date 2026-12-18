import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankBoundary
import Q5Bounds.Q5.Lower.Frontend.CodeJointLocal

/-! # The preorder of the terminal site

Transport the original setup's preorder along the same three context maps
used for the forcing laws. This retains the tighter bounds on reflexivity
and transitivity needed to lower active entries.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded localExtension)

theorem preorderAt {n : Nat} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    {Ω : List (HF.Formula 1)} (e : Force.extend α (expanded (target (site Ω))) Γ) :
    Force.Preorder Γ (targetSite α) := by
  let Ξ := full (Joint.augment (baseList (site Ω)))
  have data := setupSite (collectionInputs (Operation.base Ξ))
  have i := Select.localExtension (target (site Ω)) Prepared.Bearing.HeadSite.R
  exact ((data.order.map i).map (localExtension _)).map e

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Union
end
