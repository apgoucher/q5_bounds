import Q5Bounds.Q5.Lower.MatrixEvalSyntax

/-! # Interpretation of matrix tests with a uniform quantifier bound

Only the quantified variables are bounded. Polynomial expressions
and pairing still take their full natural number values. -/
namespace Q5Bounds.Q5.Lower.MatrixEval

def P.limited (L : Nat) (ρ : Nat → Nat) : P → Prop
  | .eq x y => x.eval ρ = y.eval ρ
  | .lt x y => x.eval ρ < y.eval ρ
  | .neg p => ¬ p.limited L ρ
  | .either p q => p.limited L ρ ∨ q.limited L ρ
  | .both p q => p.limited L ρ ∧ q.limited L ρ
  | .imp p q => p.limited L ρ → q.limited L ρ
  | .iff p q => p.limited L ρ ↔ q.limited L ρ
  | .all i p => ∀ x, x < L → p.limited L (extend ρ i x)
  | .ex i p => ∃ x, x < L ∧ p.limited L (extend ρ i x)

end Q5Bounds.Q5.Lower.MatrixEval
