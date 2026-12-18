import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerTest
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeet
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeetFixed

/-! Both active images at the first mix agree by testing their common
image at the original test, after reflecting its fixed earlier cut. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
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

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open GraphKit.Orders (relationF stepF dep_relation dep_step dep_triple)
open Decide PinBuild
open GroundRules (Rule Ready)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {s t X Y U v k g : Fin n} {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open GraphKit.Orders (dep_fire dep_con coordinateF)
open Greatest.Permutation (Row openRow)
variable {δ r z τ' i' x' b' j k' l h : Fin n}
variable {R S y' p' u : Fin n}
open Source.Forcing.Realize (tests)
open Measure.Pinned (Registry)
open private Five.arrows Five.Arrows Five.Arrows.gr Five.Arrows.down
  Five.Arrows.first Five.Arrows.second Five.eqs Five.carrierImages
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseGraph
open private Five.gaps from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight

attribute [local irreducible] anchor matrix regularF level Pin.carrier cutF

set_option maxHeartbeats 180000 in
theorem meetsFirst (Ω : List (HF.Formula 1)) : MeetsFirst Ω := by
  intro n Γ f ext laws _ _ g X U V h u fst τ t lt co m Δ j v i x x' p y p' y' a b test use
  have e := Force.comp ext v
  have z := fst.map v
  have c := carry v co
  rw [renCoord] at c
  have T := tables e
  have J := graphFacts e
  have reg := (PinBuild.threeCuts (j:=j ∘ f) z.chain.middle.ground J.1 T).1.reg
  have gap := (Five.gaps (j:=graphMap (j ∘ f)) J.1).1
  have sd := Five.Arrows.second (Five.arrows (j:=graphMap (j ∘ f)) J.2)
  apply pad (d:=2^245+140+2^222+2^232) _ (by decide)
  refine withMeet e z.chain.middle T.u T.v reg (pad gap (by decide))
    sd (carry v lt) c a b (of_decide_eq_true rfl) ?_
  intro k Ξ r w l Z d
  have co' := carry w c
  rw [renCoord] at co'
  rw [rename]
  refine withFixedHead (Force.comp e w) d.source d.linked co' d.below
    (of_decide_eq_true rfl) ?_
  intro k' Ξ' r' w' b₀ cut low
  have v' := Force.comp w w'
  have v₀ := Force.comp v v'
  have s := d.map w'
  have h := carry v₀ co
  have h' := carry v' test
  rw [renCoord] at h
  rw [renTest] at h'
  have ok := (fst.map v₀).trigger (Force.comp ext v₀) (laws.map v₀)
    (carry v₀ lt) h h' s.source s.image s.linked s.below cut low
  exact use v' (r' Z) ⟨s.left,s.right,pad ok (by decide)⟩

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
