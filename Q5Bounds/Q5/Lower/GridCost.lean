import Q5Bounds.Q5.Lower.Allowance
import Q5Bounds.Q5.Lower.GridImage
import Q5Bounds.Q5.Lower.GridLine

/-! # Charging the syntax estimates to later grid entries

Every pair of grid steps pays for one exponentiation. Sixteen steps
suffice for both triple exponentials, the intervening polynomial and
the final frame overhead. The caller can leave the remaining eight
steps unused.
-/
namespace Q5Bounds.Q5.Lower
open FiniteTable
open private polynomial from Q5Bounds.Q5.Lower.Allowance

private theorem polynomial_next {a b : Nat} (lo : 100 ≤ b) (le : a ≤ 2^b) :
    10^12 * (a+100)^10 ≤ 2^(2^b) := by
  have big : 10^12 ≤ 2^b :=
    Nat.le_trans (by decide : 10^12 ≤ 2^40)
      (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ 10^12 * (2^b+100)^10 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right le 100) _)
    _ ≤ (2^b)^32 := polynomial big
    _ ≤ 2^(2^b) := by
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (stretch (by omega))

private theorem exp_le {a b c : Nat} (ab : a ≤ b) (bc : 2^b ≤ c) : 2^a ≤ c :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide) ab) bc

theorem cost_after_gaps {x : Nat → Nat} {L V d j : Nat}
    (jump : ∀ i, j ≤ i → i ≤ j+14 → 2 ^ x i ≤ x (i+2))
    (large : 100 ≤ x j) (len : L ≤ x j) (wide : V ≤ capCost L) (deep : d ≤ capCost L) :
    last V (cutCost d 18+11) + 1 ≤ x (j+16) := by
  have step (i : Nat) (h : i ≤ 14) : 2 ^ x (j+i) ≤ x (j+i+2) :=
    jump _ (Nat.le_add_right ..) (Nat.add_le_add_left h j)
  have growing (i : Nat) (h : i ≤ 14) : x (j+i) ≤ x (j+i+2) :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (step i h)
  have s₄ : 100 ≤ x (j+4) :=
    large.trans ((growing 0 (by decide)).trans (growing 2 (by decide)))
  have first : expand L ≤ 2 ^ x (j+4) := Nat.pow_le_pow_right (by decide)
    (exp_le (exp_le len (step 0 (by decide))) (step 2 (by decide)))
  have middle : 10^12 * (expand L+100)^10 ≤ x (j+8) :=
    (polynomial_next s₄ first).trans (exp_le (step 4 (by decide)) (step 6 (by decide)))
  have fit : capCost L ≤ x (j+14) :=
    exp_le (exp_le (exp_le middle (step 8 (by decide))) (step 10 (by decide))) (step 12 (by decide))
  have s₁₄ : 100 ≤ x (j+14) := s₄.trans ((growing 4 (by decide)).trans
    ((growing 6 (by decide)).trans ((growing 8 (by decide)).trans
      ((growing 10 (by decide)).trans (growing 12 (by decide))))))
  apply Nat.le_trans _ ((stretch (by omega : 20 ≤ x (j+14))).trans (step 14 (by decide)))
  unfold last cutCost
  omega

variable {A : BinaryFamily} {m N L V d j : Nat} {x : Nat → Nat}

theorem GridSeed.price16 (g : GridSeed A m N x) (lo : 100 ≤ j) (hi : j+16 ≤ N)
    (len : L ≤ x j) (wide : V ≤ capCost L) (deep : d ≤ capCost L) :
    last V (cutCost d 18+11) + 1 ≤ x (j+16) := by
  apply cost_after_gaps _ (lo.trans (g.index_le (by omega))) len wide deep
  intro i start stop
  cases i with
  | zero => omega
  | succ i => exact g.gap (i := i) (by omega) (by omega)

theorem GridSeed.price (g : GridSeed A m N x) (lo : 100 ≤ j) (hi : j+24 ≤ N)
    (len : L ≤ x j) (wide : V ≤ capCost L) (deep : d ≤ capCost L) :
    last V (cutCost d 18+11) + 1 ≤ x (j+24) :=
  (g.price16 lo (by omega) len wide deep).trans (g.mono (by omega) hi)

end Q5Bounds.Q5.Lower
