import Q5Bounds.Q5.Lower.CodePair
import Q5Bounds.Q5.Lower.Request

/-!
# Numerical codes for individual lines

The source has one sort, one unary function and one binary predicate.
A variable carries its de Bruijn index and a tag distinguishing the two
contexts. The argument lists of a function and a predicate have fixed
arities. A substitution is a list in the order of the source context.
-/

namespace Q5Bounds.Q5.Lower.LineCode

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open LaverWA0.WholenessProof (lang)
open CodePair

variable {B F G S : SortContext lang} {s : lang.SortSymbol}

mutual
  def term : {s : lang.SortSymbol} → Term lang B F s → Nat
    | _, .bvar v => join 0 v.index
    | _, .fvar v => join 1 v.index
    | _, .app _ ts => join 2 (args ts)

  def args : {S : SortContext lang} → Arguments lang B F S → Nat
    | _, .nil => 0
    | _, .cons t ts => join (term t) (args ts)
end

def formula : {B F : SortContext lang} → Formula lang B F → Nat
  | _, _, .falsum => join 0 0
  | _, _, .truth => join 1 0
  | _, _, .rel _ ts => join 2 (args ts)
  | _, _, .equal t u => join 3 (join (term t) (term u))
  | _, _, .neg a => join 4 (formula a)
  | _, _, .conj a b => join 5 (join (formula a) (formula b))
  | _, _, .disj a b => join 6 (join (formula a) (formula b))
  | _, _, .imp a b => join 7 (join (formula a) (formula b))
  | _, _, .iff a b => join 8 (join (formula a) (formula b))
  | _, _, .forallE _ a => join 9 (formula a)
  | _, _, .existsE _ a => join 10 (formula a)

def subst : {F : SortContext lang} → VariableSubstitution lang F [] G → Nat
  | [], _ => 0
  | _ :: _, ρ => join 1 (join (term (ρ .here)) (subst (fun i => ρ (.there i))))

private theorem join_bound {a b x y k : Nat}
    (l : x ≤ bound a) (r : y ≤ bound b) (room : max a b + 2 ≤ k) :
    join x y ≤ bound k :=
  (step (l.trans (mono (Nat.le_max_left a b)))
    (r.trans (mono (Nat.le_max_right a b)))).trans (mono room)

private theorem two {a b x y k i : Nat} (tag : i ≤ 10)
    (l : x ≤ bound a) (r : y ≤ bound b) (room : max 10 (max a b + 2) + 2 ≤ k) :
    join i (join x y) ≤ bound k :=
  join_bound (tag.trans (CodePair.self 10)) (join_bound l r le_rfl) room

private theorem term_pos (t : Term lang B F s) : 1 ≤ termSize t := by
  cases t <;> rw [termSize] <;> omega

mutual
  private theorem term_small {s : lang.SortSymbol} (t : Term lang B F s) : term t ≤ bound (12 * termSize t) := by
    cases t with
    | bvar v | fvar v =>
      rw [term,termSize]
      exact join_bound (CodePair.self _) (CodePair.self _) (by omega)
    | app _ ts =>
      rw [term,termSize]
      exact join_bound (CodePair.self _) (args_small ts) (by omega)

  private theorem args_small {S : SortContext lang} (ts : Arguments lang B F S) : args ts ≤ bound (12 * argsSize ts + 2) := by
    cases ts with
    | nil => exact Nat.zero_le _
    | cons t ts =>
      rw [args,argsSize]
      exact join_bound (term_small t) (args_small ts) (by have := term_pos t; omega)
end

theorem term_bound (t : Term lang B F s) : term t ≤ bound (16 * (termSize t + 1)) :=
  (term_small t).trans (mono (by omega))

theorem formula_bound (a : Formula lang B F) : formula a ≤ bound (16 * (formulaSize a + 1)) := by
  induction a with
  | truth | falsum =>
    rw [formula,formulaSize]
    exact join_bound (CodePair.self _) (CodePair.self _) (by omega)
  | rel _ ts =>
    rw [formula,formulaSize]
    exact join_bound (CodePair.self _) (args_small ts) (by omega)
  | equal t u =>
    rw [formula,formulaSize]
    exact two (by decide) (term_small t) (term_small u) (by omega)
  | neg a ih | forallE _ a ih | existsE _ a ih =>
    rw [formula,formulaSize]
    exact join_bound (CodePair.self _) ih (by omega)
  | conj a b ih jh | disj a b ih jh | imp a b ih jh | iff a b ih jh =>
    rw [formula,formulaSize]
    exact two (by decide) ih jh (by omega)

theorem subst_bound (ρ : VariableSubstitution lang F [] G) :
    subst ρ ≤ bound (16 * (substitutionSize ρ + 1)) := by
  induction F with
  | nil => exact Nat.zero_le _
  | cons s F ih =>
    rw [subst,substitutionSize]
    exact two (by decide) (term_bound _) (ih _) (by omega)

private theorem variable_eq {v w : Variable B s} (h : v.index = w.index) : v = w := by
  induction v with
  | here => cases w <;> simp [Variable.index] at *
  | there v ih =>
    cases w with
    | here => simp [Variable.index] at h
    | there w => exact congrArg Variable.there (ih (Nat.succ.inj h))

mutual
  theorem term_eq {s : lang.SortSymbol} {a b : Term lang B F s}
      (h : term a = term b) : a = b := by
    cases a <;> cases b <;> simp [term] at h
    · rw [variable_eq h]
    · rw [variable_eq h]
    · rw [args_eq h]

  theorem args_eq {S : SortContext lang} {a b : Arguments lang B F S}
      (h : args a = args b) : a = b := by
    cases a <;> cases b
    · rfl
    · rw [args,args,join_eq] at h
      rw [term_eq h.1,args_eq h.2]
end

/-- Once the two variable contexts are fixed, the natural number
identifies the whole formula, including the body of every quantifier. -/
theorem formula_injective : Function.Injective (formula (B := B) (F := F)) := by
  intro a
  induction a <;> intro b h <;> cases b <;> simp [formula] at h
  · rfl
  · rfl
  · rw [args_eq h]
  · rw [term_eq h.1,term_eq h.2]
  all_goals
    first
    | exact congrArg _ (by solve_by_elim)
    | obtain ⟨hx,hy⟩ := h; exact congrArg₂ _ (by solve_by_elim) (by solve_by_elim)

theorem formula_eq {a b : Formula lang B F} : formula a = formula b ↔ a = b :=
  formula_injective.eq_iff

theorem subst_eq {ρ η : VariableSubstitution lang F [] G}
    (h : subst ρ = subst η) : @ρ = @η := by
  induction F with
  | nil => funext _ i; cases i
  | cons s F ih =>
    rw [subst,subst,join_eq,join_eq] at h
    have tail := ih h.2.2
    funext _ i
    cases i with
    | here => exact term_eq h.2.1
    | there i => exact congrArg (fun f : VariableSubstitution lang F [] G => f i) tail

end Q5Bounds.Q5.Lower.LineCode
