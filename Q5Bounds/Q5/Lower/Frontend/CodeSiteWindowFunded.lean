import Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowChecks
import Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowDescent
import Q5Bounds.Q5.Lower.Frontend.CodeSiteFunded

/-! # Registered descent and least-index selection at the same site -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction CodeInduction.ForcedFinish
variable {Ω : List (HF.Formula 1)}

theorem reflected (paid : closedAtInput descentRule.sentence ∈ Ω) : Reflects Ω := by
  intro n Γ α B δ K σ c J S U W M h r y X a e un cut vh vr ys xs yx
  exact a.reflect e un cut vh vr ys xs yx paid

theorem windowsWithRoster {ps : List (HF.Formula 5)}
    (R : SuppliesRoster (Funded.inputs ps)) : WindowChecks (Funded.inputs ps) :=
  WindowChecks.ofRoster (reflected Funded.windowDescent) R
    Funded.possiblePaid Funded.firstPossible

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
end
