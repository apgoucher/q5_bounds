import Mathlib.Data.Nat.Pairing
/-! # A quadratic pairing bound for the proof supplied to a guarded input

The pairing used by the Henkin schedule exponentiates its left argument.
For proof lengths we use the square shells of `Nat.pair` instead. -/
namespace Q5Bounds.Q5.Lower.CodePair

abbrev join := Nat.pair
theorem join_eq {a b c d : Nat} : join a b = join c d ↔ a = c ∧ b = d := Nat.pair_eq_pair
def bound (k : Nat) := 2^(2^k)

theorem mono {i j : Nat} (h : i ≤ j) : bound i ≤ bound j :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

theorem self (x : Nat) : x ≤ bound x :=
  Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_of_lt Nat.lt_two_pow_self)

theorem step {x y k : Nat} (l : x ≤ bound k) (r : y ≤ bound k) :
    join x y ≤ bound (k+2) := by
  have two : 2 ≤ bound k := mono (Nat.zero_le k)
  have h := Nat.mul_le_mul_left (bound k) two
  have aux : max x y + 1 ≤ bound k ^ 2 := by rw [Nat.pow_two]; omega
  refine (Nat.pair_lt_max_add_one_sq x y).le.trans
    ((Nat.pow_le_pow_left aux 2).trans ?_)
  unfold bound
  rw [← Nat.pow_mul,← Nat.pow_mul, Nat.pow_add 2 k 2]

end Q5Bounds.Q5.Lower.CodePair
