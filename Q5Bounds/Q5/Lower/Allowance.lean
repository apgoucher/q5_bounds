import Q5Bounds.Q5.Lower.Numerical
import Q5Bounds.Q5.Lower.Reserve

/-! # Elementary bounds for proof codes and their clients -/
namespace Q5Bounds.Q5.Lower

/-- Room for the fixed reflection deduction of height 2^256 + 101. -/
def allowance := 2^257
def expand (x : Nat) := 2 ^ (2 ^ (2 ^ x))
def work (x : Nat) := expand (10^12 * (x+100)^10)
def capCost (x : Nat) := work (expand x)

theorem stretch {x : Nat} (h : 20 ≤ x) : x * 32 ≤ 2^x := by
  induction x, h using Nat.le_induction with
  | base => decide
  | succ x h ih =>
    rw [Nat.pow_succ,Nat.succ_mul,Nat.mul_two]
    exact Nat.add_le_add ih (le_trans (Nat.le_mul_of_pos_left _ (show 0 < x by omega)) ih)

private theorem polynomial {x : Nat} (hx : 10^12 ≤ x) : 10^12 * (x+100)^10 ≤ x^32 := by
  have le : x+100 ≤ x^2 := by
    rw [Nat.pow_two]
    have h := Nat.mul_le_mul_left x (show 2 ≤ x by omega)
    omega
  calc
    _ ≤ x * (x^2)^10 := Nat.mul_le_mul hx (Nat.pow_le_pow_left le _)
    _ = x^21 := by rw [← Nat.pow_mul, Nat.mul_comm, ← Nat.pow_succ]
    _ ≤ x^32 := Nat.pow_le_pow_right (by omega) (by decide)

theorem expand_mono {x y : Nat} (h : x ≤ y) : expand x ≤ expand y :=
  Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h))

end Q5Bounds.Q5.Lower
