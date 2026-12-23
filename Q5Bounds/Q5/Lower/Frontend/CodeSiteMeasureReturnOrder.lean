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

open private firstShows from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMovesDown
namespace High

/-- The outer witness is guarded by membership in the set, the inner one
by the bounded graph of its bijection. -/
theorem downPointed (i j : Fin r)
    (guard : ∀ {m} (a b : Fin m) (Q : HF.Formula (m+1)), depth Q ≤ 500 →
      Guard (andF (Superhuge.bijective 0 a.succ b.succ) Q)) :
    Down (Two.orderType i j) (180*T) := by
  let P := andF (preserves (0 : Fin (r+2))) (entry 0 j.succ.succ 1)
  let Q := andF (Superhuge.bijective 0 1 i.succ.succ) P
  have h₁ : depth P ≤ 100 := pointedPairSize r j
  have h₂ : depth Q ≤ 200 := by
    have b := bijectiveSize (0 : Fin (r+2)) 1 i.succ.succ
    unfold Q
    rw [GraphKit.depth_and]
    omega
  have h₃ : depth (ex Q) ≤ 300 := by rw [GraphKit.depth_ex];omega
  have h₄ : depth (andF (.mem 0 i.succ) (ex Q)) ≤ 400 := by rw [GraphKit.depth_and,depth];omega
  have h₅ : depth (ex (andF (.mem 0 i.succ) (ex Q))) ≤ 1000 := by
    rw [GraphKit.depth_ex];omega
  have g : Guard Q := guard 0 i.succ P (h₁.trans (by decide))
  have e : Guard (andF (.mem 0 i.succ) (ex Q)) :=
    liftGuard (guardShows (j:=i) (firstShows (B:=ex Q) 0 i.succ
      (h₃.trans (by decide))) (by decide))
  change Down (ex (andF (.mem 0 i.succ) (ex Q))) (180*T)
  intro n Γ α D S p c σ s pt ns yes
  exact pad (downEx e
    (downAnd (downMem 0 i.succ)
      (downEx g (downAnd (liftDown (downBijection 0 1 i.succ.succ))
        (downAnd (liftDown (downPreserves (0 : Fin (r+2))))
          (liftDown (Cross.downEntry 0 j.succ.succ 1)) (h₁.trans (by decide)))
          (h₂.trans (by decide)))
        (h₃.trans (by decide)))
      (h₄.trans (by decide)))
    h₅ s pt ns yes) (by decide)

end High
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
