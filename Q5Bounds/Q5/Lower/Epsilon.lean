import Q5Bounds.Q5.Lower.Diagonal
import Q5Bounds.Q5.Lower.Cantor

/-! # The finite-type diagonal as a symbol allowance

The grid must cover the larger of the fixed allowance and the diagonal
at 2^2046. The bill includes the compiled proof and the extra point used
to initialise the diagram.
-/
namespace Q5Bounds.Q5.Lower
open Hierarchy

def symbolLimit := max allowance (fastEpsilon (2^2046))

theorem allowance_le_limit : allowance ≤ symbolLimit := le_max_left ..

theorem epsilon_le_limit : fastEpsilon (2^2046) ≤ symbolLimit := le_max_right ..

def bill (L : Nat) := last (capCost L) (cutCost (capCost L) 18 + 11) + 1

theorem below_bill {L B V d : Nat} (big : L ≤ B)
    (wide : V ≤ capCost L) (deep : d ≤ capCost L) :
    last V (cutCost d 18+11) + 1 ≤ bill B := by
  have inc : capCost L ≤ capCost B :=
    expand_mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (expand_mono big) _) _))
  unfold bill last cutCost
  omega

def gridLimit := bill symbolLimit

end Q5Bounds.Q5.Lower
