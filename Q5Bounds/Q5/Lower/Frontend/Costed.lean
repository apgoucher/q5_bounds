import Q5Bounds.Q5.Lower.Frontend.SourceReplay
import Q5Bounds.Q5.Lower.Frontend.BinderCost
import Q5Bounds.Q5.Lower.Frontend.LogicCost

/-! # Composing priced deductions

The witnesses remain ordinary frontend proofs. Clients can compose
their bounds without unfolding the proof terms. A cut uses the larger
branch height plus introduction and application, even if the body
uses the assumption repeatedly.
-/
namespace Q5Bounds.Frontend.Source.Deduction
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Q5Bounds.Frontend.Proof
variable {F : Ctx} {Γ : Assumptions F} {p q : Form F}
  {k d r e : Nat} {s : Kind} {b : Form (s :: F)}

theorem hyp (i : Ref Γ p) : Deduction Γ p 0 0 :=
  ⟨.hyp i, le_rfl, le_rfl⟩

theorem weaken (a : Deduction Γ p k d) (q : Form F) :
    Deduction (q :: Γ) p k (d + 1) := by
  obtain ⟨t,tk,td⟩ := a
  exact ⟨t.weaken q,tk,Nat.succ_le_succ td⟩

theorem lift (a : Deduction Γ p k d) (s : Kind) :
    Deduction (liftHyps s Γ) (p.weakenFree s) k (d + 1) := by
  obtain ⟨t,tk,td⟩ := a
  exact ⟨t.lift s, (rank_lift s t).le.trans tk, (height_lift s t).le.trans (Nat.succ_le_succ td)⟩

theorem mp (f : Deduction Γ (p.imp q) k d) (a : Deduction Γ p r e) :
    Deduction Γ q (max r k) (max e d + 1) := by
  obtain ⟨t,tk,td⟩ := f
  obtain ⟨u,ur,ue⟩ := a
  exact ⟨t.mp u,max_le_max ur tk,Nat.succ_le_succ (max_le_max ue td)⟩

theorem intro (a : Deduction (p :: Γ) q k d) :
    Deduction Γ (p.imp q) (max k (formulaRank (p.imp q))) (d + 1) := by
  obtain ⟨t,tk,td⟩ := a
  exact ⟨t.intro, max_le_max tk le_rfl, Nat.succ_le_succ td⟩

theorem cut (a : Deduction Γ p r e) (body : Deduction (p :: Γ) q k d) :
    Deduction Γ q (max r (max k (formulaRank (p.imp q)))) (max e (d+1) + 1) :=
  body.intro.mp a

theorem allI (a : Deduction (liftHyps s Γ) b k d) :
    Deduction Γ (b.forallFreeTop s) (max k (formulaRank b + 2)) (d + 1) := by
  obtain ⟨t,tk,td⟩ := a
  refine ⟨.allI t,?_, Nat.succ_le_succ td⟩
  rw [rank,formulaRank_all]
  exact max_le_max tk le_rfl

theorem allE (a : Deduction Γ (b.forallFreeTop s) k d) (x : Expr F s) :
    Deduction Γ (b.instantiateFreeTop x) (max k (formulaRank b + 3)) (d + 1) := by
  obtain ⟨t,tk,td⟩ := a
  refine ⟨t.allE x,?_,?_⟩
  · rw [rank_allE]; exact max_le_max tk le_rfl
  · rw [height_allE]; exact Nat.succ_le_succ td

theorem exE (a : Deduction Γ (b.existsFreeTop s) k d)
    (body : Deduction (b :: liftHyps s Γ) (q.weakenFree s) r e) :
    Deduction Γ q (max k (max r (max (formulaRank b) (formulaRank q + 1) + 4)))
      (max d (e+3) + 1) := by
  obtain ⟨t,tk,td⟩ := a
  obtain ⟨u,ur,ue⟩ := body
  refine ⟨t.exE u,?_,?_⟩
  · rw [rank_exE]; exact max_le_max tk (max_le_max ur le_rfl)
  · rw [height_exE]; exact Nat.succ_le_succ (max_le_max td (Nat.add_le_add_right ue 3))

theorem andI (a : Deduction Γ p k d) (b : Deduction Γ q r e) :
    Deduction Γ (p.conj q) (max r (max k (formulaRank (p.imp (q.imp (p.conj q))))))
      (max e (d+1) + 1) := by
  obtain ⟨t,tk,td⟩ := a
  obtain ⟨u,ur,ue⟩ := b
  refine ⟨t.andI u,?_,?_⟩
  · rw [rank_andI]; exact max_le_max ur (max_le_max tk le_rfl)
  · rw [height_andI]; exact Nat.succ_le_succ (max_le_max ue (Nat.succ_le_succ td))

theorem backward (a : Deduction Γ (p.iff q) k d) :
    Deduction Γ (q.imp p) (max k (formulaRank ((p.iff q).imp (q.imp p)))) (d+1) := by
  obtain ⟨t,tk,td⟩ := a
  refine ⟨t.backward,?_,?_⟩
  · rw [rank_backward]; exact max_le_max tk le_rfl
  · rw [height_backward]; exact Nat.succ_le_succ td

theorem left (a : Deduction Γ (p.conj q) k d) :
    Deduction Γ p (max k (formulaRank ((p.conj q).imp p))) (d+1) := by
  obtain ⟨t,tk,td⟩ := a
  refine ⟨t.left,?_,?_⟩
  · rw [rank_left]; exact max_le_max tk le_rfl
  · rw [height_left]; exact Nat.succ_le_succ td

theorem right (a : Deduction Γ (p.conj q) k d) :
    Deduction Γ q (max k (formulaRank ((p.conj q).imp q))) (d+1) := by
  obtain ⟨t,tk,td⟩ := a
  refine ⟨t.right,?_,?_⟩
  · rw [rank_right]; exact max_le_max tk le_rfl
  · rw [height_right]; exact Nat.succ_le_succ td

variable {c : Formula language [s] F}

theorem allEBound (a : Deduction Γ (.forallE s c) k d) (x : Expr F s) :
    Deduction Γ (c.instantiateTop x) (max k (formulaRank c + 3)) (d+1) := by
  obtain ⟨t,tk,td⟩ := a
  refine ⟨t.allEBound x,?_,?_⟩
  · rw [rank_allEBound]; exact max_le_max tk le_rfl
  · rw [height_allEBound]; exact Nat.succ_le_succ td

theorem exIBound (c : Formula language [s] F) (x : Expr F s)
    (a : Deduction Γ (c.instantiateTop x) k d) :
    Deduction Γ (.existsE s c) (max k (max (sortRank s) (formulaRank c) + 2)) (d+1) := by
  obtain ⟨t,tk,td⟩ := a
  refine ⟨.exIBound c x t,?_,?_⟩
  · rw [rank_exIBound]; exact max_le_max tk le_rfl
  · rw [height_exIBound]; exact Nat.succ_le_succ td

theorem eqSubstBound {x y : Expr F s} (h : Deduction Γ (.equal x y) k d)
    (c : Formula language [s] F) (a : Deduction Γ (c.instantiateTop x) r e) :
    Deduction Γ (c.instantiateTop y) (max r (max k (formulaRank c + 4))) (max e (d+1) + 1) := by
  obtain ⟨t,tk,td⟩ := h
  obtain ⟨u,ur,ue⟩ := a
  refine ⟨t.eqSubstBound c u,?_,?_⟩
  · rw [rank_eqSubstBound]; exact max_le_max ur (max_le_max tk le_rfl)
  · rw [height_eqSubstBound]; exact Nat.succ_le_succ (max_le_max ue (Nat.succ_le_succ td))

end Q5Bounds.Frontend.Source.Deduction
