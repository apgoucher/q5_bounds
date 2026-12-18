import Q5Bounds.Tables.Actions
import Q5Bounds.Tables.TermBounds

namespace LaverWA0

open Q5Bounds (FiniteTable LDTerm)
open Q5Bounds.FiniteTable (BinaryFamily)
open Q5Bounds.LDTerm (numeral numeral_eval numeral_depth)

/-- The compiler uses one-generator LD terms to name the actions on a route. -/
abbrev Term := LDTerm

abbrev Term.eval {s : Nat} (T : FiniteTable s) (t : Term) := t.tableEval T

/-- A positive table key has a term whose depth is independent of the table degree. -/
theorem positiveKey {a : Nat} (positive : 0 < a) :
    ∃ t : Term, t.depth < a ∧ ∀ (A : BinaryFamily) m, t.eval (A m) = a % 2^m := by
  refine ⟨numeral (a-1),by rw [numeral_depth]; omega,?_⟩
  intro A m
  rw [Term.eval, numeral_eval, show a-1+1 = a by omega]

end LaverWA0
