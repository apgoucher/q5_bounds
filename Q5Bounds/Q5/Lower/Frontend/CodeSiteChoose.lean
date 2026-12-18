import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMix
import Q5Bounds.Q5.Lower.Frontend.CodeJointLookup

/-! # Forcing site selection in the decoder's actual joint theory -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Source.Forcing.Realize

theorem chooseFromMix {h : Nat} (law : closedAtInput domainLaw ∈ Ω)
    (graph : closedAtInput Critical.graph ∈ Ω)
    (mix : Pf (context (setupTheory Ω)) (telescope 19 2 mixes) h)
    (height : h ≤ 2^253-3304) :
    Pf (Line.acceptable :: setupTheory Ω) (chosen HeadSite.R) (2^253-2048) :=
  Five.choose (k:=4) (u:=block) (d:=3) (q:=2) (N:=1) (z:=0)
    (setupKept graph) (groundAt Ω) (allocate law mix height) blockPrice
    (by unfold Pin.P; decide) (fun _ _ _ _ => remaining)

open Search.Reflection Search.Reflection.Operation Search.Reflection.Operation.Forward
open Search.Reflection.Operation.Forward.Joint

abbrev initial (Ω : List (HF.Formula 1)) :=
  withCollection (Operation.base (Joint.full (Joint.augment (Lookup.baseList Ω))))

theorem keptInitial {u : HF.Formula 1} (i : u ∈ Ω) : u ∈ initial Ω := by
  have a : u ∈ Joint.augment (Lookup.baseList Ω) :=
    .tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ i))))
  have k : u ∈ Joint.full (Joint.augment (Lookup.baseList Ω)) :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ (.tail _ a))))))
  exact collectionKept (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ k))))))

/-- This is the exact choice field for `Lookup.Plan Ω`, with
`HeadSite.R`. Both registrations descend from the original background. -/
theorem chooseForLookup {h : Nat} (law : closedAtInput domainLaw ∈ Ω)
    (graph : closedAtInput Critical.graph ∈ Ω)
    (mix : Pf (context (Lookup.target Ω)) (telescope 19 2 mixes) h)
    (height : h ≤ 2^253-3304) :
    Pf (Line.acceptable :: Lookup.target Ω) (chosen HeadSite.R) (2^253-2048) :=
  chooseFromMix (Ω:=initial Ω) (keptInitial law) (keptInitial graph) mix height

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
