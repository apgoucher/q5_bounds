import Q5Bounds.Q5.Lower.RejectPath
import Q5Bounds.Q5.Lower.RejectPatterns
import Q5Bounds.Q5.Lower.RejectChecks

/-! # Detecting a nonvacuous occurrence in a Hilbert axiom

The body of a vacuous quantifier has the same code as the original
formula. Its free variables keep their indices. Its bound variables
refer to binders introduced inside that formula, so they also keep
their indices. This repeated-slot test also checks the conclusion in
the existential elimination schema.
-/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)
open CodePair (join join_eq)
open LineCode (formula term args)
open Coding (pair)
open VariableSubstitution (liftBound weakenBound boundId freeId of_renaming)

variable {T : Theory lang} {B C F : SortContext lang} {a : OpenFormula lang F}

private structure Keep (β : VariableSubstitution lang B C F)
    (σ : VariableSubstitution lang F C F) : Prop where
  bound : ∀ {s} (i : Variable B s), ∃ j, β i = .bvar j ∧ j.index = i.index
  free : ∀ {s} (i : Variable F s), σ i = .fvar i

namespace Keep

variable {β : VariableSubstitution lang B C F} {σ : VariableSubstitution lang F C F}

private theorem up (h : Keep β σ) (s : lang.SortSymbol) :
    Keep (liftBound s β) (weakenBound s σ) where
  bound i := by
    cases i with
    | here => exact ⟨.here,rfl,rfl⟩
    | there i =>
      obtain ⟨j,hj,eq⟩ := h.bound i
      refine ⟨.there j,?_,congrArg Nat.succ eq⟩
      change (β i).weakenBound s = _
      rw [hj]
      rfl
  free i := congrArg (Term.weakenBound (σ := lang) s) (h.free i)

private theorem terms (h : Keep β σ) {s : lang.SortSymbol} (t : Term lang B F s) :
    term (t.substituteMapped β σ) = term t := by
  induction t using Term.rec (motive_2 := fun _ (ts : Arguments lang B F _) =>
    args (ts.substituteMapped β σ) = args ts) with
  | bvar i =>
    obtain ⟨j,hj,eq⟩ := h.bound i
    rw [Term.substituteMapped,hj,term,term,eq]
  | fvar i => rw [Term.substituteMapped,h.free]; rfl
  | app _ _ ih => exact congrArg (join 2) ih
  | nil => rfl
  | cons _ _ ih jh => exact congrArg₂ join ih jh

private theorem formulas (h : Keep β σ) (p : Formula lang B F) :
    formula (p.substituteMapped β σ) = formula p := by
  induction p generalizing C with
  | falsum | truth => rfl
  | rel r ts =>
    match r,ts with
    | (), .cons x (.cons y .nil) =>
      simp only [Formula.substituteMapped,Arguments.substituteMapped,formula,args,h.terms]
  | equal => simp only [Formula.substituteMapped,formula,h.terms]
  | neg _ ih => exact congrArg (join 4) (ih h)
  | conj _ _ ih jh | disj _ _ ih jh | imp _ _ ih jh | iff _ _ ih jh =>
    rw [Formula.substituteMapped,formula,formula,ih h,jh h]
  | forallE s _ ih | existsE s _ ih =>
    rw [Formula.substituteMapped,formula,formula,ih (h.up s)]

end Keep

theorem code_vacuous (p : OpenFormula lang F) (s : lang.SortSymbol) :
    formula (p.weakenFree s).abstractFreeTop = formula p := by
  have eq : p.weakenFree s = p.substituteMapped boundId (of_renaming (VariableRenaming.weaken s)) :=
    (Formula.substituteMapped_of_renaming _ p).symm
  rw [eq,Formula.abstractFreeTop,Substitution.abstractFreeTop,Formula.substitute,
    Formula.substituteMapped_comp]
  apply Keep.formulas
  exact ⟨(fun i => nomatch i),fun _ => rfl⟩

namespace Pattern

private def impl (p q : Pattern) := node (.lit 7) (node p q)
private def uni (p : Pattern) := node (.lit 9) p
private def someOf (p : Pattern) := node (.lit 10) p

def vacuous : Pattern := impl x (uni x)
def eliminate : Pattern := impl (uni (impl x y)) (impl (someOf x) y)

theorem vacuous_iff (n : Nat) :
    vacuous.Matches n ↔ ∃ p, n = join 7 (join p (join 9 p)) := by
  constructor
  · rintro ⟨p,_,_,_,e⟩
    exact ⟨p,e⟩
  · rintro ⟨p,e⟩
    exact ⟨p,0,0,0,e⟩

theorem eliminate_iff (n : Nat) :
    eliminate.Matches n ↔ ∃ p q,
      n = join 7 (join (join 9 (join 7 (join p q))) (join 7 (join (join 10 p) q))) := by
  constructor
  · rintro ⟨p,q,_,_,e⟩
    exact ⟨p,q,e⟩
  · rintro ⟨p,q,e⟩
    exact ⟨p,q,0,0,e⟩

end Pattern

def VacuousShape (f k : Nat) : Prop :=
  (k = 22 → Pattern.vacuous.Matches f) ∧ (k = 24 → Pattern.eliminate.Matches f)

theorem vacuous_shape (ax : HilbertBaseAxiom lang a) :
    VacuousShape (formula a) (ProofCode.tag ax) := by
  cases ax <;> simp [VacuousShape,ProofCode.tag]
  · apply (Pattern.vacuous_iff _).mpr
    simp only [Formula.forallFreeTop,formula,code_vacuous]
    exact ⟨_,rfl⟩
  · apply (Pattern.eliminate_iff _).mpr
    rw [Formula.forallFreeTop, Formula.existsFreeTop,formula,formula,formula,formula]
    rename_i s p q
    refine ⟨formula p.abstractFreeTop,formula q,?_⟩
    change join 7 (join (join 9 (join 7 (join (formula p.abstractFreeTop)
      (formula (q.weakenFree s).abstractFreeTop)))) _) = _
    rw [code_vacuous]

/-- The field comparison takes place only when both parts of the header
are available under the bound. -/
def badVacuity : P :=
  .ex 9 (.ex 10 (.both (.eq (.var 6) (pair (E.var 9) (.var 10)))
    (.neg (.both (.imp (.eq (.var 7) (.lit 22)) Pattern.vacuous.accept)
      (.imp (.eq (.var 7) (.lit 24)) Pattern.eliminate.accept)))))

theorem vacuity_fields {L : Nat} {ρ : Nat → Nat} :
    badVacuity.limited L ρ ↔ ∃ i f, i < L ∧ f < L ∧ ρ 6 = join i f ∧ ¬ VacuousShape f (ρ 7) := by
  let env := fun i f => extend (extend ρ 9 i) 10 f
  change (∃ i, i < L ∧ ∃ f, f < L ∧ ρ 6 = join i f ∧
    ¬ ((ρ 7 = 22 → Pattern.vacuous.accept.limited L (env i f)) ∧
       (ρ 7 = 24 → Pattern.eliminate.accept.limited L (env i f)))) ↔ _
  have ok (i f : Nat) (lt : f < L) :
      ((ρ 7 = 22 → Pattern.vacuous.accept.limited L (env i f)) ∧
       (ρ 7 = 24 → Pattern.eliminate.accept.limited L (env i f))) ↔ VacuousShape f (ρ 7) := by
    rw [Pattern.accept_iff _ _ _ lt,Pattern.accept_iff _ _ _ lt]
    rfl
  constructor
  · rintro ⟨i,hi,f,hf,e,h⟩
    exact ⟨i,f,hi,hf,e,fun a => h ((ok i f hf).mpr a)⟩
  · rintro ⟨i,f,hi,hf,e,h⟩
    exact ⟨i,hi,f,hf,e,fun a => h ((ok i f hf).mp a)⟩

theorem badVacuity_safe : Safe T badVacuity := by
  intro G b D L ρ node fields hit
  obtain ⟨i,f,_,_,e,no⟩ := vacuity_fields.mp hit
  have eq := node.symm.trans fields
  rw [e,ProofCode.tree.eq_def,join_eq,join_eq] at eq
  rw [← eq.1.2] at no
  cases D <;> simp only [join_eq] at eq
  case logical_axiom ax =>
    rw [← eq.2.1] at no
    exact no (vacuous_shape ax)
  all_goals exact no ⟨fun e => by omega,fun e => by omega⟩

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath
