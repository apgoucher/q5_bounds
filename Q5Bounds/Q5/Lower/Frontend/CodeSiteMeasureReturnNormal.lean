import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnRules
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMovesDown
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphOrderSupport
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueDomain

/-! Completeness ascends using old representatives for both arguments of the selected graph. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open GraphKit.Orders (edgeF cutF carrierF)
open Order.Compose (done Hit Goal)
open Order.Compose.Joint.Ordinals
open Force (Pf T K Site valid named get pad ap carry comp carryValid carryEdge carryTr tr edge N)
open Decide
open Measure.Pinned (targetSite sourceSite)
open Prepared.Bearing.HeadSite (expanded)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross

open private singleDown totalDown rangeDown
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMovesDown

namespace High

theorem downMap (f a b : Fin r) : Down (Superhuge.mapOn f a b) (170*T) :=
  Down.raise (liftDown (Cross.downAnd (singleDown f 2 1 2 0 1 0)
    (Cross.downAnd (totalDown f a b 1 0) (rangeDown f a b) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl))) (by decide)

/-- Both graph ports are bounded; no guard on arbitrary raw pairs is needed. -/
private theorem intersects (f a : Fin r) :
    Up (.all (.all (.imp (entry f.succ.succ 1 0)
      (Superhuge.subset a.succ.succ 0)))) (48*T) := by
  let B := Superhuge.subset a.succ.succ 0
  let P := (entry f.succ.succ 1 0).imp B
  have h : Cross.Up P (36*T) := Cross.Up.raise
    (Cross.upImp (downEntry f.succ.succ 1 0) (SeedTests.upSubset a.succ.succ 0)
      (of_decide_eq_true rfl)) (by decide)
  have right : Supported P 0 f.succ.succ 900 :=
    supportedEntry f.succ.succ (.inr rfl) (of_decide_eq_true rfl)
  have left : Supported (.all P) 0 f.succ 906 :=
    Supported.all (i:=0) (l:=f.succ) (supportedEntry f.succ.succ
      (.inl rfl) (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upSupported f left
    (upSupported f.succ right h (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
    s.toState pt ns yes) (by decide)

theorem upComplete (i j : Fin r)
    (guard : ∀ {m} (a b : Fin m), Guard (Superhuge.mapOn 0 a.succ b.succ))
    (down : ∀ {m} (f a b : Fin m), Down (Superhuge.mapOn f a b) (170*T)) :
    Up (Superhuge.complete i j) (210*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upGuard (liftGuard (guardMem j)) (downMem 0 j.succ)
    (upGuard (guard 0 i.succ) (down 0 1 i.succ.succ)
      (upEx (upAnd (upMem 0 i.succ.succ.succ)
        (intersects 1 0) (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) s pt ns yes) (by decide)

end High
end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
