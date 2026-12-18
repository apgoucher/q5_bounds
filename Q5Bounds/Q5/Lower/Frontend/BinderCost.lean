import Q5Bounds.Compiler.Substitution
import Q5Bounds.Frontend.Binders
import Q5Bounds.Q5.Lower.Frontend.Meter

/-! Symbolic costs for the binder rules. Only an implication or a
quantifier appearing in the actual proof can contribute to the rank.
Renaming a context or changing the syntax by definitional transport
introduces no additional axiom. -/
namespace Q5Bounds.Frontend.Proof
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Metatheory.Formula (forall_close)

variable {F : Ctx} {s : language.SortSymbol} {Γ : Assumptions F} {q : Form F}
  {p : Form (s :: F)} {b : Formula language [s] F} {x y z : Expr F s}

@[simp] theorem height_cast {a b : Form F} (e : a = b) (d : Proof Γ a) :
    height (e ▸ d : Proof Γ b) = d.height := by
  cases e
  rfl

theorem height_mpr {a b : Form F} (eq : a = b) (e : Proof Γ a = Proof Γ b) (d : Proof Γ b) :
    height (e.mpr d) = d.height := by
  cases eq
  rfl

theorem height_mpCast {a b : Form F} (eq : a = b) (e : Proof Γ a = Proof Γ b) (d : Proof Γ a) :
    height (e.mp d) = d.height := by
  cases eq
  rfl

private theorem height_ctxCast {Δ : Assumptions F} (eq : Γ = Δ)
    (e : Proof Γ q = Proof Δ q) (d : Proof Δ q) : height (e.mpr d) = d.height := by
  cases eq
  rfl

@[simp] theorem rank_cast {a b : Form F} (e : a = b) (d : Proof Γ a) :
    rank (e ▸ d : Proof Γ b) = d.rank := by
  cases e
  rfl

theorem rank_mpr {a b : Form F} (eq : a = b) (e : Proof Γ a = Proof Γ b) (d : Proof Γ b) :
    rank (e.mpr d) = d.rank := by
  cases eq
  rfl

theorem rank_mpCast {a b : Form F} (eq : a = b) (e : Proof Γ a = Proof Γ b) (d : Proof Γ a) :
    rank (e.mp d) = d.rank := by
  cases eq
  rfl

private theorem rank_ctxCast {Δ : Assumptions F} (eq : Γ = Δ)
    (e : Proof Γ q = Proof Δ q) (d : Proof Δ q) : rank (e.mpr d) = d.rank := by
  cases eq
  rfl

@[simp] theorem height_lift (s : language.SortSymbol) (d : Proof Γ q) :
    (d.lift s).height = d.height + 1 := by
  let σ : Actual F (s :: F) := VariableSubstitution.of_renaming (VariableRenaming.weaken s)
  have h (a : Form F) : a.weakenFree s = a.substituteFree σ :=
    (Formula.substituteMapped_of_renaming (VariableRenaming.weaken s) a).symm
  have g : liftHyps s Γ = Γ.map (fun a => a.substituteFree σ) :=
    congrArg (fun f => Γ.map f) (funext h)
  unfold lift id
  erw [height_ctxCast g, height_mpr (h q), height]

@[simp] theorem rank_lift (s : language.SortSymbol) (d : Proof Γ q) :
    (d.lift s).rank = d.rank := by
  let σ : Actual F (s :: F) := VariableSubstitution.of_renaming (VariableRenaming.weaken s)
  have h (a : Form F) : a.weakenFree s = a.substituteFree σ :=
    (Formula.substituteMapped_of_renaming (VariableRenaming.weaken s) a).symm
  have g : liftHyps s Γ = Γ.map (fun a => a.substituteFree σ) :=
    congrArg (fun f => Γ.map f) (funext h)
  unfold lift id
  erw [rank_ctxCast g, rank_mpr (h q), rank]

theorem formulaRank_abstract (p : Form (s :: F)) :
    formulaRank p.abstractFreeTop = formulaRank p := formulaRank_subst p _

theorem formulaRank_weaken {B : Ctx} (a : Formula language B F) (s : language.SortSymbol) :
    formulaRank (a.weakenFree s) = formulaRank a := by
  rw [show a.weakenFree s = a.substituteFree (VariableSubstitution.of_renaming (VariableRenaming.weaken s))
    from (Formula.substituteMapped_of_renaming (VariableRenaming.weaken s) a).symm]
  exact formulaRank_subst a _

theorem formulaRank_all (p : Form (s :: F)) :
    formulaRank (p.forallFreeTop s) = formulaRank p + 2 := by
  rw [Formula.forallFreeTop,formulaRank,formulaRank_abstract]

theorem formulaRank_ex (p : Form (s :: F)) :
    formulaRank (p.existsFreeTop s) = max (sortRank s) (formulaRank p) := by
  rw [Formula.existsFreeTop,formulaRank,formulaRank_abstract]

@[simp] theorem height_allEBound (d : Proof Γ (.forallE s b)) (x : Expr F s) :
    (d.allEBound x).height = d.height + 1 := by
  simp only [allEBound,height,Nat.max_zero]

@[simp] theorem rank_allEBound (d : Proof Γ (.forallE s b)) (x : Expr F s) :
    (d.allEBound x).rank = max d.rank (formulaRank b + 3) := by
  have h : formulaRank (b.instantiateTop x) = formulaRank b := formulaRank_subst b _
  simp only [allEBound,rank,formulaRank,h]
  omega

@[simp] theorem height_allE (d : Proof Γ (p.forallFreeTop s)) (x : Expr F s) :
    (d.allE x).height = d.height + 1 := by
  erw [allE,height_cast,height_allEBound]
  rfl

@[simp] theorem rank_allE (d : Proof Γ (p.forallFreeTop s)) (x : Expr F s) :
    (d.allE x).rank = max d.rank (formulaRank p + 3) := by
  erw [allE,rank_cast,rank_allEBound,formulaRank_abstract]
  rfl

private theorem weakenedAll (p : Form (s :: F)) :
    (p.forallFreeTop s).weakenFree s = .forallE s (p.abstractFreeTop.weakenFree s) := by
  simp [Formula.forallFreeTop]

@[simp] theorem height_allEHere {Δ : Assumptions (s :: F)}
    (d : Proof Δ ((p.forallFreeTop s).weakenFree s)) :
    d.allEHere.height = d.height + 1 := by
  unfold allEHere id
  erw [height_cast,height_allEBound,height_mpCast (weakenedAll p)]

@[simp] theorem rank_allEHere {Δ : Assumptions (s :: F)}
    (d : Proof Δ ((p.forallFreeTop s).weakenFree s)) :
    d.allEHere.rank = max d.rank (formulaRank p + 3) := by
  unfold allEHere id
  erw [rank_cast,rank_allEBound,rank_mpCast (weakenedAll p),formulaRank_weaken,formulaRank_abstract]

@[simp] theorem height_exE (d : Proof Γ (p.existsFreeTop s))
    (body : Proof (p :: liftHyps s Γ) (q.weakenFree s)) :
    (d.exE body).height = max d.height (body.height + 3) + 1 := by
  simp only [exE,height,Nat.max_zero]

@[simp] theorem rank_exE (d : Proof Γ (p.existsFreeTop s))
    (body : Proof (p :: liftHyps s Γ) (q.weakenFree s)) :
    (d.exE body).rank = max d.rank (max body.rank
      (max (formulaRank p) (formulaRank q + 1) + 4)) := by
  have h : sortRank s ≤ 1 := by cases s <;> decide
  simp only [exE,rank,formulaRank_all,formulaRank_ex,formulaRank,formulaRank_weaken]
  omega

@[simp] theorem height_openClose {G : Ctx} (a : Form G) (d : Proof [] (forall_close a)) :
    (openClose a d).height = d.height + 2 * G.length := by
  induction G with
  | nil => rfl
  | cons i G ih =>
    change Proof [] (forall_close (a.forallFreeTop i)) at d
    change (allEHere (lift i (openClose (a.forallFreeTop i) d))).height = d.height + 2 * (i :: G).length
    rw [height_allEHere,height_lift,ih,List.length_cons]
    omega

theorem rank_openClose {G : Ctx} (a : Form G) (d : Proof [] (forall_close a)) :
    (openClose a d).rank ≤ max d.rank (formulaRank a + 2 * G.length + 1) := by
  induction G with
  | nil => exact Nat.le_max_left _ _
  | cons i G ih =>
    change Proof [] (forall_close (a.forallFreeTop i)) at d
    change (allEHere (lift i (openClose (a.forallFreeTop i) d))).rank ≤
      max d.rank (formulaRank a + 2 * (i :: G).length + 1)
    rw [rank_allEHere,rank_lift,List.length_cons]
    have h := ih (a.forallFreeTop i) d
    rw [formulaRank_all] at h
    omega

theorem formulaRank_close {G : Ctx} (p : Form G) :
    formulaRank (forall_close p) = formulaRank p + 2 * G.length := by
  induction G with
  | nil => rfl
  | cons i G ih =>
    change formulaRank (forall_close (p.forallFreeTop i)) = _
    rw [ih,formulaRank_all,List.length_cons]
    omega

@[simp] theorem height_allIBound (body : Proof (liftHyps s Γ) (b.openBoundTop s)) :
    (allIBound (b := b) body).height = body.height + 1 := by
  rw [allIBound,height_cast,height]

@[simp] theorem rank_allIBound (body : Proof (liftHyps s Γ) (b.openBoundTop s)) :
    (allIBound (b := b) body).rank = max body.rank (formulaRank b + 2) := by
  rw [allIBound,rank_cast,rank,Formula.forallFreeTop_openBoundTop,formulaRank]

@[simp] theorem height_exEBound (d : Proof Γ (.existsE s b))
    (body : Proof (b.openBoundTop s :: liftHyps s Γ) (q.weakenFree s)) :
    (d.exEBound body).height = max d.height (body.height + 3) + 1 := by
  rw [exEBound,height_exE,height_cast]

theorem formulaRank_open (b : Formula language [s] F) :
    formulaRank (b.openBoundTop s) = formulaRank b := by
  rw [← formulaRank_abstract (b.openBoundTop s),Formula.abstractFreeTop_openBoundTop]

@[simp] theorem rank_exEBound (d : Proof Γ (.existsE s b))
    (body : Proof (b.openBoundTop s :: liftHyps s Γ) (q.weakenFree s)) :
    (d.exEBound body).rank = max d.rank (max body.rank
      (max (formulaRank b) (formulaRank q + 1) + 4)) := by
  rw [exEBound,rank_exE,rank_cast,formulaRank_open]

@[simp] theorem height_exIBound (b : Formula language [s] F) (x : Expr F s)
    (d : Proof Γ (b.instantiateTop x)) : (exIBound b x d).height = d.height + 1 := by
  simp only [exIBound,height,Nat.max_zero]

@[simp] theorem rank_exIBound (b : Formula language [s] F) (x : Expr F s)
    (d : Proof Γ (b.instantiateTop x)) :
    (exIBound b x d).rank = max d.rank (max (sortRank s) (formulaRank b) + 2) := by
  have h : formulaRank (b.instantiateTop x) = formulaRank b := formulaRank_subst b _
  simp only [exIBound,rank,formulaRank,h]
  omega

@[simp] theorem height_exI (p : Form (s :: F)) (x : Expr F s)
    (d : Proof Γ (p.instantiateFreeTop x)) : (exI p x d).height = d.height + 1 := by
  erw [exI,height_exIBound,height_cast]

@[simp] theorem rank_exI (p : Form (s :: F)) (x : Expr F s)
    (d : Proof Γ (p.instantiateFreeTop x)) :
    (exI p x d).rank = max d.rank (max (sortRank s) (formulaRank p) + 2) := by
  erw [exI,rank_exIBound,rank_cast,formulaRank_abstract]

private theorem weakenedEx (p : Form (s :: F)) :
    (p.existsFreeTop s).weakenFree s = .existsE s (p.abstractFreeTop.weakenFree s) := by
  simp [Formula.existsFreeTop]

@[simp] theorem height_exIHere {Δ : Assumptions (s :: F)} (d : Proof Δ p) :
    d.exIHere.height = d.height + 1 := by
  erw [exIHere,height_mpr (weakenedEx p),height_exIBound,height_cast]

@[simp] theorem rank_exIHere {Δ : Assumptions (s :: F)} (d : Proof Δ p) :
    d.exIHere.rank = max d.rank (max (sortRank s) (formulaRank p) + 2) := by
  erw [exIHere,rank_mpr (weakenedEx p),rank_exIBound,rank_cast,formulaRank_weaken,formulaRank_abstract]

@[simp] theorem height_eqRefl (x : Expr F s) : (eqRefl (Γ := Γ) x).height = 0 := rfl
@[simp] theorem rank_eqRefl (x : Expr F s) : (eqRefl (Γ := Γ) x).rank = 0 := rfl

@[simp] theorem height_eqSubstBound (e : Proof Γ (.equal x y)) (b : Formula language [s] F)
    (a : Proof Γ (b.instantiateTop x)) :
    (eqSubstBound e b a).height = max a.height (e.height + 1) + 1 := by
  simp only [eqSubstBound,height,Nat.max_zero]

@[simp] theorem rank_eqSubstBound (e : Proof Γ (.equal x y)) (b : Formula language [s] F)
    (a : Proof Γ (b.instantiateTop x)) :
    (eqSubstBound e b a).rank = max a.rank (max e.rank (formulaRank b + 4)) := by
  have h (z : Expr F s) : formulaRank (b.instantiateTop z) = formulaRank b := formulaRank_subst b _
  simp only [eqSubstBound,rank,formulaRank,h]
  omega

@[simp] theorem height_eqSubst (e : Proof Γ (.equal x y)) (p : Form (s :: F))
    (a : Proof Γ (p.instantiateFreeTop x)) :
    (eqSubst e p a).height = max a.height (e.height + 1) + 1 := by
  erw [eqSubst,height_cast,height_eqSubstBound,height_cast]

@[simp] theorem rank_eqSubst (e : Proof Γ (.equal x y)) (p : Form (s :: F))
    (a : Proof Γ (p.instantiateFreeTop x)) :
    (eqSubst e p a).rank = max a.rank (max e.rank (formulaRank p + 4)) := by
  erw [eqSubst,rank_cast,rank_eqSubstBound,rank_cast,formulaRank_abstract]

end Q5Bounds.Frontend.Proof
