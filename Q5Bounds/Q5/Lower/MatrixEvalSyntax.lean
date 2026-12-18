import Mathlib.Data.Nat.Pairing

/-! Expressions and predicate evaluation for finite arithmetic tables. -/

namespace Q5Bounds.Q5.Lower.MatrixEval

inductive Op where
  | add | mul | pair

inductive E where
  | var (i : Nat)
  | lit (n : Nat)
  | bin (op : Op) (x y : E)

inductive P where
  | eq (x y : E)
  | lt (x y : E)
  | neg (p : P)
  | both (p q : P)
  | either (p q : P)
  | imp (p q : P)
  | iff (p q : P)
  | all (i : Nat) (p : P)
  | ex (i : Nat) (p : P)

def Op.eval : Op → Nat → Nat → Nat
  | .add => Nat.add
  | .mul => Nat.mul
  | .pair => Nat.pair

def E.eval (ρ : Nat → Nat) : E → Nat
  | .var i => ρ i
  | .lit n => n
  | .bin op x y => op.eval (x.eval ρ) (y.eval ρ)

def extend (ρ : Nat → Nat) (i x j : Nat) := if j = i then x else ρ j

def P.eval (ρ : Nat → Nat) : P → Prop
  | .eq x y => x.eval ρ = y.eval ρ
  | .lt x y => x.eval ρ < y.eval ρ
  | .neg p => ¬ p.eval ρ
  | .either p q => p.eval ρ ∨ q.eval ρ
  | .both p q => p.eval ρ ∧ q.eval ρ
  | .imp p q => p.eval ρ → q.eval ρ
  | .iff p q => p.eval ρ ↔ q.eval ρ
  | .all i p => ∀ x, p.eval (extend ρ i x)
  | .ex i p => ∃ x, p.eval (extend ρ i x)

end Q5Bounds.Q5.Lower.MatrixEval
