import Q5Bounds.Frontend.Classes
import Q5Bounds.Q5.Lower.Frontend.BinderCost
import Q5Bounds.Q5.Lower.Frontend.LogicCost

/-!
# Pricing comprehension, hereditary induction and PA induction

Rank is insensitive to the parameter renamings. The two steps for each
parameter in a closed schema reopen it by lifting and specialisation.
-/

namespace Q5Bounds.Frontend

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive

variable {F : Ctx} {Γ : Assumptions F} {P Q : Form (.raw :: F)}

theorem rank_underParam (i : Kind) (P : Form (.raw :: F)) :
    formulaRank (underParam i P) = formulaRank P := by
  simp only [underParam, Formula.renameFree, Renaming.free, Formula.rename]
  rw [← Formula.substituteMapped_of_renaming _ P]
  exact formulaRank_subst P (Substitution.free_map
    (VariableSubstitution.of_renaming (VariableRenaming.lift (VariableRenaming.weaken i))))

theorem rank_belongs (x : Raw F) (C : Cls F) :
    formulaRank (belongs x C) = 1 := rfl

theorem rank_guard (x : Raw F) :
    formulaRank (RawAccessibleNames.guard x) = 11 := rfl

theorem rank_classLaw (P : Form (.raw :: F)) :
    formulaRank (classLaw P) = max 1 (formulaRank P) + 4 := by
  unfold classLaw
  rw [Proof.formulaRank_all, formulaRank, rank_belongs, rank_underParam]
  omega

theorem rank_children (P : Form (.raw :: F)) :
    formulaRank (children P) = formulaRank P + 4 := by
  unfold children
  rw [Proof.formulaRank_all, formulaRank, rank_underParam]
  simp only [member, formulaRank]
  omega

theorem rank_progressive (P : Form (.raw :: F)) :
    formulaRank (progressive P) = formulaRank P + 7 := by
  unfold progressive
  rw [Proof.formulaRank_all, formulaRank, rank_children]
  omega

theorem rank_hereditary (P : Form (.raw :: F)) :
    formulaRank (hereditary P) = max 10 (formulaRank P) + 4 := by
  unfold hereditary
  rw [Proof.formulaRank_all, formulaRank, rank_guard]
  omega

namespace Proof

@[simp] theorem height_classOf (P : Form (.raw :: F)) :
    (classOf (Γ := Γ) P).height = 2 * F.length + Γ.length := by
  simp only [classOf, height_useLemma, height_openClose]
  erw [height_cast, height, Nat.zero_add]

theorem rank_classOf (P : Form (.raw :: F)) :
    (classOf (Γ := Γ) P).rank ≤ max 1 (formulaRank P) + 2 * F.length + 5 := by
  unfold classOf
  rw [rank_useLemma]
  apply (rank_openClose _ _).trans
  dsimp only
  erw [rank_cast, rank]
  change max (formulaRank (Metatheory.Formula.forall_close
      (Item1Comprehension.comprehension (σ := language) (N := Kind.raw) (S := Kind.cls)
        ⟨.belongs, rfl⟩ P))) _ ≤ _
  rw [← classLaw_formula, formulaRank_close, formulaRank_ex, rank_classLaw]
  simp only [sortRank]
  omega

@[simp] theorem height_classCase {q : Form F}
    (body : Proof (classLaw P :: liftHyps .cls Γ) (q.weakenFree Kind.cls)) :
    (classCase P body).height = max (2 * F.length + Γ.length) (body.height + 3) + 1 := by
  rw [classCase, height_exE, height_classOf]

theorem rank_classCase {q : Form F}
    (body : Proof (classLaw P :: liftHyps .cls Γ) (q.weakenFree Kind.cls)) :
    (classCase P body).rank ≤ max (max 1 (formulaRank P) + 2 * F.length + 5)
      (max body.rank (max (max 1 (formulaRank P) + 4) (formulaRank q + 1) + 4)) := by
  rw [classCase, rank_exE, rank_classLaw]
  exact max_le_max (rank_classOf _) le_rfl

@[simp] theorem height_progressiveTransfer
    (law : Proof Γ ((Q.iff P).forallFreeTop Kind.raw))
    (prog : Proof Γ (progressive P)) :
    (progressiveTransfer law prog).height = max (law.height + 13) (prog.height + 7) := by
  simp only [progressiveTransfer, forward, backward, height,
    height_allEHere, height_lift]
  erw [height_allEHere, height_allEHere, height_lift, height_cast]
  simp only [height, height_lift]
  erw [height_lift]
  omega

theorem rank_progressiveTransfer
    (law : Proof Γ ((Q.iff P).forallFreeTop Kind.raw))
    (prog : Proof Γ (progressive P)) :
    (progressiveTransfer law prog).rank ≤
      max (max law.rank prog.rank) (max (formulaRank P) (formulaRank Q) + 8) := by
  simp only [progressiveTransfer, forward, backward, rank,
    rank_allEHere, rank_lift, rank_progressive, formulaRank, rank_children,
    rank_underParam, member]
  erw [rank_allEHere, rank_allEHere, rank_lift, rank_cast]
  simp only [rank, rank_lift, formulaRank, rank_underParam, rank_children]
  erw [rank_lift]
  simp only [← Nat.add_max_add_right, Nat.max_le]
  repeat' apply And.intro
  all_goals omega

/-- The branch using the class has a fixed length. Only the branch opening
the comprehension leaf depends on the numbers of parameters and hypotheses. -/
@[simp] theorem height_hereditaryInduction (P : Form (.raw :: F)) :
    (hereditaryInduction (Γ := Γ) P).height = max (2 * F.length + Γ.length) 23 + 1 := by
  simp only [hereditaryInduction, height_classCase]
  erw [height_cast]
  simp only [height, forward, height_allEHere, height_lift]
  erw [height_lift, height_progressiveTransfer, height_allE]
  rfl

theorem rank_hereditaryInduction (P : Form (.raw :: F)) :
    (hereditaryInduction (Γ := Γ) P).rank ≤
      max (max 1 (formulaRank P) + 2 * F.length + 5) (max (formulaRank P + 13) 21) := by
  unfold hereditaryInduction
  apply (rank_classCase _).trans
  dsimp only
  erw [rank_cast]
  simp only [rank, forward, rank_allEHere, rank_lift, rank_progressive,
    rank_hereditary, formulaRank, rank_guard, rank_belongs, rank_underParam]
  apply max_le_max le_rfl
  repeat' apply max_le
  · erw [rank_lift]
    apply (rank_progressiveTransfer _ _).trans
    simp only [rank, rank_belongs, rank_underParam]
    omega
  · exact Nat.zero_le _
  · change 12 ≤ _
    omega
  all_goals omega

@[simp] theorem height_paInduction (p : Form (.num :: F)) (params : ∀ s ∈ F, s = Kind.num)
    (arith : Arithmetic p) (base : Proof Γ (p.instantiateFreeTop numZero))
    (step : Proof (p :: liftHyps .num Γ) (atSuccessor p)) :
    (paInduction p params arith base step).height =
      max (max (step.height + 2) (base.height + 1) + 1) (2 * F.length + Γ.length) + 1 := by
  simp only [paInduction, id, height, height_andI]
  erw [height_cast, height_cast, height_useLemma, height_openClose, height, height, height,
    Nat.zero_add]

open private LaverWA0.ScopeArithmetic.allN from Q5Bounds.Compiler.Calculus

theorem formulaRank_induction (p : Formula language [.num] F) :
    formulaRank (ScopeArithmetic.inductionFormula p) = formulaRank p + 5 := by
  simp only [ScopeArithmetic.inductionFormula, LaverWA0.ScopeArithmetic.allN, formulaRank,
    Formula.instantiateTop, formulaRank_subst]
  omega

theorem rank_paInduction (p : Form (.num :: F)) (params : ∀ s ∈ F, s = Kind.num)
    (arith : Arithmetic p) (base : Proof Γ (p.instantiateFreeTop numZero))
    (step : Proof (p :: liftHyps .num Γ) (atSuccessor p)) :
    (paInduction p params arith base step).rank ≤
      max (max base.rank step.rank) (formulaRank p + max 8 (2 * F.length + 6)) := by
  simp only [paInduction, id, rank, rank_andI]
  erw [rank_cast, rank_cast, rank_useLemma]
  apply max_le
  · simp only [rank, atSuccessor, Formula.substituteFree,
      formulaRank, Formula.instantiateTop, formulaRank_subst,
      formulaRank_abstract]
    omega
  · apply (rank_openClose (ScopeArithmetic.inductionFormula p.abstractFreeTop) _).trans
    simp only [rank, formulaRank_close, formulaRank_induction, formulaRank_abstract]
    omega

/-- An affine upper bound for one hereditary induction theorem with free
parameters, ready to use in a larger proof. -/
theorem budget_hereditaryInduction (P : Form (.raw :: F)) :
    (hereditaryInduction (Γ := []) P).budget ≤
      2 * formulaRank P + 260 * F.length + 3242 := by
  have r := rank_hereditaryInduction (Γ := []) P
  rw [budget, height_hereditaryInduction, List.length_nil]
  omega

end Proof
end Q5Bounds.Frontend
