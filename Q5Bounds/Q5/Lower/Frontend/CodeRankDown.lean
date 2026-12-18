import Q5Bounds.Q5.Lower.Frontend.CodeRankGuard

/-! # The literal members of a guarded name are guarded

Use comprehension and hereditary induction on the predicate that all
literal members are guarded. The induction step is guard introduction
for each child. -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.RankStep
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)

open private Local.Owner.renameGuard from Q5Bounds.Q5.Lower.Frontend.CodeOwnerNames

variable {F : Ctx} {Γ : Assumptions F}

private theorem childShift :
    underParam Kind.raw (guardedChildren F) = guardedChildren (.raw :: F) := by
  unfold underParam guardedChildren
  rw [rename_forall]
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  exact congrArg₂ Formula.imp rfl
    (Local.Owner.renameGuard (G := .raw :: F) (H := .raw :: .raw :: F)
      (VariableRenaming.lift (VariableRenaming.weaken Kind.raw)))

set_option maxHeartbeats 500000 in
theorem progressiveChildren :
    Deduction Γ (progressive (guardedChildren F)) 100 37 := by
  let P := guardedChildren F
  let Δ := children P :: liftHyps .raw Γ
  have h : Deduction Δ (children P) 0 0 := .hyp .here
  have m : Deduction (child F :: liftHyps .raw Δ) (child F) 0 0 := .hyp .here
  have k : Deduction (child F :: liftHyps .raw Δ) (underParam Kind.raw (guardedChildren F))
      100 20 := by
    apply (((Owner.opened h).weaken (child F)).mp m).enlarge
    · rw [formulaRank,rank_underParam]
      exact of_decide_eq_true rfl
    · decide
  rw [childShift] at k
  apply (guardI k).intro.allI.intro.allI.enlarge
  · simp only [formulaRank,formulaRank_all,rank_children]
    exact of_decide_eq_true rfl
  · decide

theorem hereditaryChildren (small : F.length ≤ 20) (short : Γ.length ≤ 20) :
    Deduction Γ (hereditary (guardedChildren F)) 100 62 := by
  have law : Deduction Γ ((progressive (guardedChildren F)).imp
      (hereditary (guardedChildren F))) 100 61 := by
    refine ⟨Proof.hereditaryInduction _,?_,?_⟩
    · apply (rank_hereditaryInduction _).trans
      have e : formulaRank (guardedChildren F) = 15 := rfl
      rw [e]
      omega
    · rw [height_hereditaryInduction]
      omega
  exact law.mp progressiveChildren

theorem descend (small : F.length ≤ 20) (short : Γ.length ≤ 20) :
    Deduction (liftHyps .raw Γ)
      ((guarded F).imp (guardedChildren F)) 100 64 := by
  apply (Owner.opened (hereditaryChildren small short)).enlarge <;> exact of_decide_eq_true rfl

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.RankStep
