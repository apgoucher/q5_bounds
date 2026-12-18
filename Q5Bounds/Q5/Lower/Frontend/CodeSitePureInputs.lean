import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerStages
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoiceSetup
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFinish
import Q5Bounds.Q5.Lower.Frontend.CodeSitePureRegular
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairFinish

/-! # Which laws still have to be supplied by the forced rank -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Q5Bounds.Q5.Lower.Frontend.CodeRegion

open Regularity (registration)

/-- Deductions still required after constructing names for pairs, unions and the finite ordinals. -/
structure Remaining (Ω : List (HF.Formula 1)) : Prop where
  decideHead : Power.Recode.AtHead Ω
  collection : Test Ω collectionF
  selector : Transversal.Setup Ω
  measure : Test Ω Measure.inRank

theorem Remaining.residual (r : Remaining Ω) (paid : closedAtInput registration.sentence ∈ Ω)
    (powerPaid : closedAtInput Power.rule.sentence ∈ Ω)
    (recodePaid : closedAtInput Power.Recode.rule.sentence ∈ Ω)
    (selectorPaid : closedAtInput Transversal.selection.rule.sentence ∈ Ω)
    (numerical : Component Ω Line.omegaF)
    (unionPaid : ∀ r ∈ Union.rules, closedAtInput r.sentence ∈ Ω) :
    Residual Ω := by
  have un : Short Ω (closedAt (PureZFCore.sentence .union)) := Union.bounded unionPaid
  have powers : Component Ω Line.powersF := Power.powers powerPaid
    (Power.Recode.ofDecision recodePaid r.decideHead)
  refine ⟨powers,common (pairing Ω) un,numerical,r.collection,?_,
    Transversal.Setup.choice r.selector selectorPaid,r.measure⟩
  intro a _
  cases a with
  | extensionality => exact extensionality Ω
  | pairing => exact Short.test (pairing Ω)
  | union => exact Short.test un
  | powerSet => exact powerSet powers
  | infinity => exact infinity numerical
  | foundation => exact foundation paid

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
