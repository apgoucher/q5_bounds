import Q5Bounds.Q5.Lower.RejectRule

/-!
# Matching repeated slots in arithmetic proof codes

A pattern contains pairs, constants and up to four slots. Each occurrence
of a slot reads the same value. A bounded search can decide the match
once its bound exceeds the code being matched. Every slot that occurs is
a component of that code, and unused slots can be filled with small values.
-/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath

open CodePair (join)
open Coding (pair)

inductive Pattern where
  | x | y | z | w
  | lit (n : Nat)
  | node (a b : Pattern)

namespace Pattern

def read {α : Type} [Coding α] (a b c d : α) : Pattern → α
  | .x => a
  | .y => b
  | .z => c
  | .w => d
  | .lit n => Coding.num n
  | .node p q => pair (read a b c d p) (read a b c d q)

def Matches (p : Pattern) (f : Nat) : Prop := ∃ a b c d, f = p.read a b c d

theorem clip (p : Pattern) (a b c d n : Nat) (h : p.read a b c d ≤ n) :
    p.read (min a n) (min b n) (min c n) (min d n) = p.read a b c d := by
  induction p with
  | x | y | z | w => exact min_eq_left h
  | lit _ => rfl
  | node p q left right =>
    change join (p.read a b c d) (q.read a b c d) ≤ n at h
    rw [read, read, left ((Nat.left_le_pair ..).trans h), right ((Nat.right_le_pair ..).trans h)]

private theorem eval_read (p : Pattern) (a b c d : E) (ρ : Nat → Nat) :
    (p.read a b c d).eval ρ = p.read (a.eval ρ) (b.eval ρ) (c.eval ρ) (d.eval ρ) := by
  induction p with
  | x | y | z | w | lit _ => rfl
  | node p q left right =>
    change join ((p.read a b c d).eval ρ) ((q.read a b c d).eval ρ) = _
    rw [left, right]
    rfl

/-- Register 10 contains the conclusion code. Registers 11–14 are private. -/
def accept (p : Pattern) : P :=
  .ex 11 (.ex 12 (.ex 13 (.ex 14
    (.eq (.var 10) (p.read (E.var 11) (.var 12) (.var 13) (.var 14))))))

private def assign (ρ : Nat → Nat) (a b c d : Nat) :=
  extend (extend (extend (extend ρ 11 a) 12 b) 13 c) 14 d

theorem accept_iff (p : Pattern) (L : Nat) (ρ : Nat → Nat) (small : ρ 10 < L) :
    p.accept.limited L ρ ↔ p.Matches (ρ 10) := by
  change (∃ a, a < L ∧ ∃ b, b < L ∧ ∃ c, c < L ∧ ∃ d, d < L ∧
    ρ 10 = (p.read (E.var 11) (.var 12) (.var 13) (.var 14)).eval (assign ρ a b c d)) ↔ _
  have eq (a b c d : Nat) :
      (p.read (E.var 11) (.var 12) (.var 13) (.var 14)).eval (assign ρ a b c d)
        = p.read a b c d := eval_read ..
  simp only [eq]
  constructor
  · rintro ⟨a,_,b,_,c,_,d,_,hit⟩
    exact ⟨a,b,c,d,hit⟩
  · rintro ⟨a,b,c,d,hit⟩
    have low (i : Nat) := lt_of_le_of_lt (min_le_right i _) small
    exact ⟨_,low a,_,low b,_,low c,_,low d,
      hit.trans (clip p a b c d _ hit.symm.le).symm⟩

/-- The finite choice is compiled into a disjunction indexed by rule tag. -/
def select (pattern : Nat → Pattern) : Nat → P
  | 0 => .lt (.lit 0) (.lit 0)
  | k+1 => .either (.both (.eq (.var 7) (.lit k)) (pattern k).accept) (select pattern k)

theorem select_iff (pattern : Nat → Pattern) (k L : Nat) (ρ : Nat → Nat) (small : ρ 10 < L) :
    (select pattern k).limited L ρ ↔ ρ 7 < k ∧ (pattern (ρ 7)).Matches (ρ 10) := by
  induction k with
  | zero =>
    change 0 < 0 ↔ _
    simp
  | succ k ih =>
    change (ρ 7 = k ∧ (pattern k).accept.limited L ρ ∨ (select pattern k).limited L ρ) ↔ _
    rw [accept_iff _ _ _ small, ih]
    by_cases tag : ρ 7 = k
    · simp [tag]
    · have lt : ρ 7 < k+1 ↔ ρ 7 < k := by omega
      simp [tag,lt]

end Pattern
end Q5Bounds.Q5.Lower.MatrixEval.RejectPath
