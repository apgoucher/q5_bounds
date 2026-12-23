import Q5Bounds.Q5.Lower.Diagonal
import Q5Bounds.Q5.Lower.Cantor

/-! # The finite-type diagonal as a symbol allowance

The line of 2^2048−1 links below θ₆ pays for hzy's larger argument
2^2046. Each type consumes three positions. After the last type,
sixteen more positions pay for compilation and four for the diagram.
-/
namespace Q5Bounds.Q5.Lower
open FiniteTable Hierarchy
variable {A : BinaryFamily} {m n : Nat}

def symbolLimit := max allowance (fastEpsilon (2^2046))

theorem allowance_le_limit : allowance ≤ symbolLimit := le_max_left ..

theorem epsilon_le_limit : fastEpsilon (2^2046) ≤ symbolLimit := le_max_right ..

def bill (L : Nat) := last (capCost L) (cutCost (capCost L) 18 + 11) + 1

private theorem below_bill {L B V d : Nat} (big : L ≤ B)
    (wide : V ≤ capCost L) (deep : d ≤ capCost L) :
    last V (cutCost d 18+11) + 1 ≤ bill B := by
  have inc : capCost L ≤ capCost B :=
    expand_mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (expand_mono big) _) _))
  unfold bill last cutCost
  omega

def gridLimit := bill symbolLimit

set_option exponentiation.threshold 257 in
private theorem fundFromGrid {N j k : Nat} {x : Nat → Nat} (hm : PeriodAtLeast32 (A m))
    (g : GridSeed A m N x) (hx : x N < theta A m 6)
    (fit : idx (k+2) ≤ j) (margin : j+21 ≤ N) (sj : 259 < j)
    (low : k < coords x 0) (hn : n ≤ bill (max allowance (fastEpsilon k))) :
    ∃ y, GridSeed A m (n+4) y ∧ y (n+4) < act A m 9 3 := by
  have diag : level k k < x j := level_lt (g.trim (show j ≤ N by omega)) fit low
  rw [level_eq] at diag
  have large : allowance < x j := by
    have first : 2 ^ 257 ≤ 2 ^ x 257 :=
      Nat.pow_le_pow_right (by decide) (g.index_le (by omega))
    have mid : 2 ^ 257 ≤ x 259 :=
      first.trans (g.gap (i := 256) (by decide) (by omega))
    exact mid.trans_lt (g.strict sj (by omega))
  have small : max allowance (fastEpsilon k) < x j := max_lt large diag
  have paid : bill (max allowance (fastEpsilon k)) ≤ x (j+16) :=
    g.price16 (by omega : 100 ≤ j) (by omega) small.le le_rfl le_rfl
  obtain ⟨t,z,lowLine,room,cap⟩ := g.lowLine (by omega : 2 < j+20) (by omega)
  have live := cap.trans ((g.mono (by omega) le_rfl).trans hx.le)
  obtain ⟨y,gg,hy⟩ := liftLowLine hm lowLine live
  have fit : n+4 ≤ t := by
    have h₁ := g.strict (by omega : j+16 < j+17) (by omega)
    have h₂ := g.strict (by omega : j+17 < j+18) (by omega)
    have h₃ := g.strict (by omega : j+18 < j+19) (by omega)
    have h₄ := g.strict (by omega : j+19 < j+20) (by omega)
    omega
  exact ⟨y, gg.trim fit, (gg.mono fit le_rfl).trans_lt hy⟩

set_option exponentiation.threshold 2048 in
theorem fundedSeed (hm : PeriodAtLeast32 (A m)) (hn : n ≤ gridLimit) :
    ∃ y, GridSeed A m (n+4) y ∧ y (n+4) < act A m 9 3 := by
  obtain ⟨endpt,line,upper⟩ := entrance_line A m hm
  obtain ⟨x,g,hx⟩ := gridOfLine hm line (higherData A m hm).mu_lt_five
  let j := idx (2^2046+2)
  have margin : j + 21 ≤ 1 * 2^2048-1 := by unfold j idx; decide
  have sj : 259 < j := by unfold j idx; decide
  -- Two exponential gaps suffice to put the diagonal argument below x 124.
  have e : 65536 ≤ x 18 :=
    (show 2^16 ≤ 2^x 16 from Nat.pow_le_pow_right (by decide) (g.index_le (by decide))).trans
      (g.gap (i := 15) (by decide) (by decide))
  have ht : 2^2046 ≤ x 20 :=
    (Nat.pow_le_pow_right (n := 2) (by decide) (show 2046 ≤ x 18 by omega)).trans
      (g.gap (i := 17) (by decide) (by decide))
  have low : 2^2046 < coords x 0 := ht.trans_lt (g.strict (by decide : 20 < 124) (by decide))
  exact fundFromGrid hm g (hx.trans upper) le_rfl margin sj low hn

theorem cost_up_to {L V d : Nat} (len : L ≤ symbolLimit)
    (wide : V ≤ capCost L) (deep : d ≤ capCost L) :
    last V (cutCost d 18+11) + 1 ≤ gridLimit :=
  below_bill len wide deep

end Q5Bounds.Q5.Lower
