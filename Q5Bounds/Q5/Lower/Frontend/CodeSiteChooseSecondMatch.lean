import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSecondLate
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeet

/-! The final edge of the retained graph. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit
open Force (Pf pad)
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Frontend.SetProof.Decide
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

variable {X h u q : Fin n}

open private Prepared.Bearing.matrixDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearingGraph
open private Given Given.mk Given.split Given.pf Given.left Given.right
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
variable {x' p' y' : Fin n}

private theorem lastArrow (scope : Force.extend f (context (setupTheory Ω)) Γ) :
    Pf Γ (entry (f 10) (f 14) (f 16)) 512 := by
  have a := Given.mk (graphFacts scope).2
    ((depth_rename (graphMap f) Prepared.Bearing.matrix).le.trans
      (Prepared.Bearing.matrixDepth.trans (by decide)))
  have c := Given.right (Given.split (Given.right (Given.split a)))
  have r := Given.left (Given.split c)
  exact pad (Given.pf (Given.right (Given.split (Given.right (Given.split r))))) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end

