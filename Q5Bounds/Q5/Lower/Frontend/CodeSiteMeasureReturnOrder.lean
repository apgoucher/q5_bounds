import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnRules
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMovesDown
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphOrder

/-! # Descent of the assertion that two membership orders are isomorphic

The guard on the bijection supplies a source name for the isomorphism.
The two entry hypotheses in the order law then ascend, so its four
universal quantifiers can be handled by ordinary descent. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth)
open Force (T pad)
open private orderSize from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphOrder
variable {r : Nat}

private def preserves (g : Fin r) : HF.Formula r :=
  .all (.all (.all (.all (.imp (entry g.succ.succ.succ.succ 3 1)
    (.imp (entry g.succ.succ.succ.succ 2 0)
      (Superhuge.both (.mem 3 2) (.mem 1 0)))))))

private theorem downPreserves (g : Fin r) : Down (preserves g) (42*T) := by
  intro n Γ α D S p c σ s pt ns yes
  let g' := g.succ.succ.succ.succ
  have both : Down (Superhuge.both (.mem (3 : Fin (r+4)) 2) (.mem 1 0)) (10*T) := by
    intro n₁ Γ₁ β D₁ S₁ q z τ a b d k
    exact pad (downAnd
      (downImp (upMem 3 2) (downMem 1 0) (of_decide_eq_true rfl))
      (downImp (upMem 1 0) (downMem 3 2) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl) a b d k) (by decide)
  exact pad (downAll (downAll (downAll (downAll
    (downImp (upEntry g' 3 1)
      (downImp (upEntry g' 2 0) both (of_decide_eq_true rfl))
      (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (of_decide_eq_true rfl) s pt ns yes) (by decide)

namespace High

theorem downOrderType (i j : Fin r)
    (guard : ∀ {m} (a b : Fin m) (Q : HF.Formula (m+1)), depth Q ≤ 500 →
      Guard (andF (Superhuge.bijective 0 a.succ b.succ) Q)) :
    Down (Superhuge.orderType i j) (180*T) := by
  have sz := orderSize i j
  have sm : depth (andF (Superhuge.bijective 0 j.succ i.succ) (preserves 0)) ≤ 1000 := by
    unfold Superhuge.orderType at sz
    rw [GraphKit.depth_ex] at sz
    exact (Nat.le_add_right _ _).trans sz
  have g : Guard (andF (Superhuge.bijective 0 j.succ i.succ) (preserves 0)) :=
    guard j i (preserves 0) (of_decide_eq_true rfl)
  intro n Γ α D S p c σ s pt ns yes
  exact pad (downEx g (downAnd (liftDown (downBijection 0 j.succ i.succ))
    (liftDown (downPreserves 0)) sm) sz s pt ns yes) (by decide)

end High
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
