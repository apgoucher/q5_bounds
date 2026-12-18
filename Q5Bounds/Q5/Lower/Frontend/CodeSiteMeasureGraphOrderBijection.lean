import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphOrderSupport

/-! # Ascent of bijections between old sets -/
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

private theorem supportedTwo (g i j u v z : Fin r) (B : HF.Formula r)
    (e : (z = i ∨ z = j) ∨ (z = u ∨ z = v)) (sm : depth B ≤ 100) :
    Supported (.imp (entry g i j) (.imp (entry g u v) B)) z g 1000 := by
  have a : depth (entry g i j) ≤ 100 := of_decide_eq_true rfl
  have b : depth (entry g u v) ≤ 100 := of_decide_eq_true rfl
  intro n Γ α D S p σ k s vq nx ny seek
  rcases e with e|e
  · exact pad (supportedEntry (B:=.imp (entry g u v) B) g e (by rw [depth];omega)
      (σ:=σ) s vq nx ny seek) (by omega)
  · exact pad (Supported.imp (A:=entry g i j)
      (supportedEntry (B:=B) g e (by omega)) (by simp only [depth];omega)
      (σ:=σ) s vq nx ny seek) (by omega)

private theorem singleUp (g : Fin r) (i j u v x y : Fin (r+3))
    (e₀ : (0 = i ∨ 0 = j) ∨ (0 = u ∨ 0 = v))
    (e₁ : (1 = i ∨ 1 = j) ∨ (1 = u ∨ 1 = v))
    (e₂ : (2 = i ∨ 2 = j) ∨ (2 = u ∨ 2 = v)) :
    Up (.all (.all (.all (.imp (entry g.succ.succ.succ i j)
      (.imp (entry g.succ.succ.succ u v) (.eq x y)))))) (48*T) := by
  intro n Γ α D S p c σ s pt ns yes
  let g' := g.succ.succ.succ
  let P := (entry g' i j).imp ((entry g' u v).imp (.eq x y))
  have a : Up P (36*T) := Up.raise (upImp (downEntry g' i j)
    (upImp (downEntry g' u v) (upEq x y) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (by decide)
  have h₀ : Supported P 0 g.succ.succ.succ 1000 :=
    supportedTwo g' i j u v 0 (.eq x y) e₀ (of_decide_eq_true rfl)
  have h₁ : Supported (.all P) 0 g.succ.succ 1006 :=
    Supported.all (i:=0) (l:=g.succ.succ)
      (supportedTwo g' i j u v 1 (.eq x y) e₁ (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have h₂ : Supported (.all (.all P)) 0 g.succ 1012 :=
    Supported.all (i:=0) (l:=g.succ)
      (Supported.all (i:=1) (l:=g.succ.succ)
      (supportedTwo g' i j u v 2 (.eq x y) e₂ (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  exact pad (upSupported g h₂ (upSupported g.succ h₁ (upSupported g.succ.succ h₀ a (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (of_decide_eq_true rfl) s pt ns yes) (by decide)

private theorem totalUp (g a b : Fin r) (i j : Fin (r+2)) :
    Up (.all (.imp (.mem 0 a.succ)
      (ex (andF (.mem 0 b.succ.succ) (entry g.succ.succ i j))))) (40*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upGuard (guardMem a) (downMem 0 a.succ)
    (upEx (upAnd (upMem 0 b.succ.succ) (upEntry g.succ.succ i j)
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl) s pt ns yes) (by decide)

private theorem rangeUp (g a b : Fin r) :
    Up (.all (.imp (.mem 0 g.succ) (ex (ex (andF (.mem 1 a.succ.succ.succ)
      (andF (.mem 0 b.succ.succ.succ) (VonNeumannArithmetic.ordered 1 0 2))))))) (40*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upGuard (guardMem g) (downMem 0 g.succ)
    (upEx (upEx (upAnd (upMem 1 a.succ.succ.succ)
      (upAnd (upMem 0 b.succ.succ.succ) (upOrdered 1 0 2)
        (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) s pt ns yes) (by decide)

theorem upBijective (g a b : Fin r) : Up (Superhuge.bijective g a b) (60*T) := by
  intro n Γ α D S p c σ s pt ns yes
  exact pad (upAnd
    (upAnd (singleUp g 2 1 2 0 1 0 (.inr (.inr rfl)) (.inl (.inr rfl)) (.inl (.inl rfl)))
      (upAnd (totalUp g a b 1 0) (rangeUp g a b) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl))
    (upAnd (totalUp g b a 0 1)
      (singleUp g 2 0 1 0 2 1 (.inl (.inr rfl)) (.inr (.inl rfl)) (.inl (.inl rfl)))
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
    s pt ns yes) (by decide)

end Cross

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
