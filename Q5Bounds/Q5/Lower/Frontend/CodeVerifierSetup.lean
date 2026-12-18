import Q5Bounds.Q5.Lower.Frontend.CodeVerifierSite
import Q5Bounds.Q5.Lower.Frontend.CodeEquationReverse
import Q5Bounds.Q5.Lower.Frontend.CodeOrderCompose
import Q5Bounds.Q5.Lower.Frontend.CodeFoundation
import Q5Bounds.Q5.Lower.Frontend.CodePrepared
import Q5Bounds.Q5.Lower.Frontend.CodeRowOpen

/-! # Connecting the prepared block and the verifier row at one site -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open Force (Pf T valid progressSite)
variable {Ω : List (HF.Formula 1)} {Ξ : List (HF.Formula 5)}

theorem verifiedSite (steps : Order.Steps (inputTheory Ω))
    (build : Atoms.Equation.Construction (inputTheory Ω))
    (u : EquationInputs (inputTheory Ω)) : SiteInfo (inputTheory Ω) :=
  siteFromInputs (steps.composition (inputEquality Ω)) (Atoms.Equation.ofConstruction build) u

theorem SiteInfo.setup (a : SiteInfo Ω)
    (seed : Pf (Line.acceptable :: Ω) Prepared.initial (2^253-1024))
    (induction : Pf (atSite Ω) Foundation.nameInduction Foundation.D) :
    Pf Ω ForcedFinish.Link.construction (2^254) :=
  Prepare.setup (Prepared.core a.data.order seed)
    ⟨a.data.order, Foundation.foundation a.data induction⟩

theorem SiteInfo.progress (a : SiteInfo Ω)
    (row : Deriv (Row.context Ξ) Row.response Row.K Row.H)
    (bound : ∀ u ∈ Ξ, GraphKit.depth u ≤ 2^246)
    (facts : ∀ u ∈ Ξ, Pf (common ++ raised Ω)
      (Force.tr progressSite 0 Force.progressSlots u) (2^253)) :
    Pf (common ++ raised Ω) progressF (2^254) :=
  Force.progressOfOrder Force.logic a.data.order (Row.progress row) bound facts

end Q5Bounds.Frontend.SetProof
end
