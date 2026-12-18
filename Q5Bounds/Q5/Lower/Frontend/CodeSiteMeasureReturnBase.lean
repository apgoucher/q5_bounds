import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnRules

/-! The first reflection has a spare middle slot. This puts both reflection predicates under the same signed action. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T get pad comp carry checkAt named tr Bundle)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {B W M L H k z J s j : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt

open Superhuge (subset domain orderType both)
open Force (edge carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt active carryEq carryActive)
open Collection.Cross (Run ReadyRooms Boxes)
variable {x y p q S u : Fin n}

attribute [local irreducible] memAt eqAt

open Collection.Cross.High (upEx upAnd upMem Up)
open private Collection.Cross.atThree Collection.Cross.atLinks
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionCross

namespace Back
variable {D : HF.Formula 3} {r a b : Fin n}

def ask (second : Bool) : HF.Formula 3 :=
  ex (andF (.mem 1 0) (andF (.mem 0 3)
    (if second then Superhuge.hugeAt 2 0 else Superhuge.hugeAt 0 3)))

theorem small (second : Bool) : depth (ask second) ≤ 99 := by
  cases second <;> decide +kernel

def Pass : Prop := ∀ (x y : Fin 4), Up (Superhuge.hugeAt x y) (239*T)

theorem pass (p : Pass) (second : Bool) : Up (ask second) (240*T) := by
  have h := small second
  simp only [ask,GraphKit.depth_ex,GraphKit.depth_and,depth] at h
  have q : Up (if second then Superhuge.hugeAt (2:Fin 4) 0 else Superhuge.hugeAt 0 3)
      (239*T) := by split <;> apply p
  intro n Γ α D S p c σ s t l b
  refine pad (upEx (upAnd (upMem 1 0) (upAnd (upMem 0 3) q ?_) ?_) ?_ s t l b) (by decide)
  all_goals simp only [GraphKit.depth_ex,GraphKit.depth_and,depth]; omega

end Back
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
