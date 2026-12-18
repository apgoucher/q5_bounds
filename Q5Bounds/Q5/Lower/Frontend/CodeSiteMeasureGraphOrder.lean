import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphOrderBijection

/-! # Ascent of order types -/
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

open Atoms.EqLogic (memAt eqAt carryEq)
open Foundation (carryMem)
open private atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private Union.botAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro
attribute [local irreducible] memAt eqAt
variable {w : Site n} {i j l : Fin r} {G : HF.Formula (r+1)}

open private supportedTwo from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphOrderBijection

private theorem entrySize (i j k : Fin r) : depth (entry i j k) = 24 := rfl
private theorem pairSize (i j k : Fin r) :
    depth (VonNeumannArithmetic.ordered i j k) = 19 := rfl

theorem bijectiveSize (g a b : Fin r) : depth (Superhuge.bijective g a b) ≤ 80 := by
  simp only [Superhuge.bijective,Superhuge.mapOn,functional,GraphKit.depth_and,
    GraphKit.depth_ex,entrySize,pairSize,depth]
  decide

private theorem orderSize (i j : Fin r) : depth (Superhuge.orderType i j) ≤ 1000 := by
  have b := bijectiveSize 0 j.succ i.succ
  simp only [Superhuge.orderType,Superhuge.both,GraphKit.depth_and,GraphKit.depth_ex,
    entrySize,depth]
  omega

private theorem orderLaw (g : Fin r) :
    Up (.all (.all (.all (.all (.imp (entry g.succ.succ.succ.succ 3 1)
      (.imp (entry g.succ.succ.succ.succ 2 0)
        (Superhuge.both (.mem 3 2) (.mem 1 0)))))))) (70*T) := by
  intro n Γ α D S p c σ s pt ns yes
  let g' := g.succ.succ.succ.succ
  let B := Superhuge.both (.mem (3 : Fin (r+4)) 2) (.mem 1 0)
  let P := (entry g' 3 1).imp ((entry g' 2 0).imp B)
  have b : Up B (10*T) := Up.raise (upAnd
    (upImp (downMem (3 : Fin (r+4)) 2) (upMem 1 0) (of_decide_eq_true rfl))
    (upImp (downMem 1 0) (upMem 3 2) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (by decide)
  have a : Up P (36*T) := Up.raise (upImp (downEntry g' 3 1)
    (upImp (downEntry g' 2 0) b (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (by decide)
  have h₀ : Supported P 0 g.succ.succ.succ.succ 1000 :=
    supportedTwo g' 3 1 2 0 0 B (.inr (.inr rfl)) (of_decide_eq_true rfl)
  have h₁ : Supported (.all P) 0 g.succ.succ.succ 1006 :=
    Supported.all (i:=0) (l:=g.succ.succ.succ)
      (supportedTwo g' 3 1 2 0 1 B (.inl (.inr rfl)) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl)
  have h₂ : Supported (.all (.all P)) 0 g.succ.succ 1012 :=
    Supported.all (i:=0) (l:=g.succ.succ)
      (Supported.all (i:=1) (l:=g.succ.succ.succ)
        (supportedTwo g' 3 1 2 0 2 B (.inr (.inl rfl)) (of_decide_eq_true rfl))
        (of_decide_eq_true rfl))
      (of_decide_eq_true rfl)
  have h₃ : Supported (.all (.all (.all P))) 0 g.succ 1018 :=
    Supported.all (i:=0) (l:=g.succ)
      (Supported.all (i:=1) (l:=g.succ.succ)
        (Supported.all (i:=2) (l:=g.succ.succ.succ)
          (supportedTwo g' 3 1 2 0 3 B (.inl (.inl rfl)) (of_decide_eq_true rfl))
          (of_decide_eq_true rfl))
        (of_decide_eq_true rfl))
      (of_decide_eq_true rfl)
  exact pad (upSupported g h₃
      (upSupported g.succ h₂
        (upSupported g.succ.succ h₁
          (upSupported g.succ.succ.succ h₀ a (of_decide_eq_true rfl))
          (of_decide_eq_true rfl))
        (of_decide_eq_true rfl))
      (of_decide_eq_true rfl) s pt ns yes) (by decide)

/-- A forced isomorphism of the membership orders still witnesses the
same order type in the target. Its four universally quantified arguments
are covered by the two graph entries. -/
theorem upOrderType (i j : Fin r) : Up (Superhuge.orderType i j) (150*T) := by
  intro n Γ α D S p c σ s pt ns yes
  have sz := orderSize i j
  unfold Superhuge.orderType at sz yes ⊢
  exact pad (upEx (upAnd (upBijective 0 j.succ i.succ) (orderLaw 0)
    (by rw [GraphKit.depth_ex] at sz; exact (Nat.le_add_right _ _).trans sz))
    sz s pt ns yes) (by decide)

end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
