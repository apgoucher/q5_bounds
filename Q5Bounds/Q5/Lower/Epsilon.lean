import Q5Bounds.Q5.Lower.Diagonal
import Q5Bounds.Q5.Lower.Cantor

/-! # The finite-type diagonal as a symbol allowance

Use the first 493 points after the initial point for the evaluation
at 120. Sixteen more pay for compilation. The resulting line lives
below θ₆ and so can be moved into the second window. -/
namespace Q5Bounds.Q5.Lower
open FiniteTable Hierarchy
variable {A : BinaryFamily} {m n s : Nat}

def symbolLimit := max allowance (fastEpsilon 120)

theorem allowance_le_limit : allowance ≤ symbolLimit := le_max_left ..

theorem epsilon_le_limit : fastEpsilon 120 ≤ symbolLimit := le_max_right ..

set_option exponentiation.threshold 512 in
theorem before_six (hm : PeriodAtLeast32 (A m)) :
    ∃ x, GridSeed A m 65535 x ∧ x 65535 < theta A m 6 ∧ symbolLimit < x 493 := by
  obtain ⟨x,g,hx⟩ := gridOfLine hm (entrance_line A m hm) (higherData A m hm).mu_lt_five
  have low : 120 < coords x 0 :=
    Nat.lt_of_lt_of_le (by decide : 120 < 124) (g.index_le (by decide))
  have room := g.trim (by decide : 493 ≤ 65535)
  have a : level 120 120 < x 493 := level_lt room (by decide) low
  rw [level_eq] at a
  have large : allowance < x 493 := by
    have first : 2 ^ 257 ≤ 2 ^ x 257 :=
      Nat.pow_le_pow_right (by decide) (g.index_le (by decide))
    have mid : 2 ^ 257 ≤ x 259 :=
      first.trans (g.gap (i := 256) (by decide) (by decide))
    exact mid.trans_lt (g.strict (by decide : 259 < 493) (by decide))
  exact ⟨x,g,hx,max_lt large a⟩

def bill (L : Nat) := last (capCost L) (cutCost (capCost L) 18 + 11) + 1

private theorem pay {y : Nat} {x : Nat → Nat} (g : GridSeed A m 65535 x) (small : y < x 493) :
    bill y ≤ x 509 :=
  g.price16 (by decide : 100 ≤ 493) (by decide) small.le le_rfl le_rfl

private theorem below_bill {L B V d : Nat} (big : L ≤ B)
    (wide : V ≤ capCost L) (deep : d ≤ capCost L) :
    last V (cutCost d 18+11) + 1 ≤ bill B := by
  have inc : capCost L ≤ capCost B :=
    expand_mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (expand_mono big) _) _))
  unfold bill last cutCost
  omega

def gridLimit := bill symbolLimit

theorem fundedDiagram (hm : PeriodAtLeast32 (A m)) (hn : n ≤ gridLimit)
    (lo : 2 ≤ s) (hi : s < n) : LiftData A m n s := by
  obtain ⟨x,g,hx,small⟩ := before_six hm
  have paid := pay g small
  obtain ⟨t,z,line,room,cap⟩ := g.lowLine (by decide : 2 < 509) (by decide)
  have live := cap.trans ((g.mono (by decide) le_rfl).trans hx.le)
  exact diagramOfGrid hm (liftLowLine hm line live) ((hn.trans paid).trans room.le) lo hi

theorem cost_up_to {L V d : Nat} (len : L ≤ symbolLimit)
    (wide : V ≤ capCost L) (deep : d ≤ capCost L) :
    last V (cutCost d 18+11) + 1 ≤ gridLimit :=
  below_bill len wide deep

end Q5Bounds.Q5.Lower
