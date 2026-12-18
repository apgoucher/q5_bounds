import Q5Bounds.Q5.Lower.AtlasConstants
import Q5Bounds.Q5.Lower.LiftBase

namespace Q5Bounds.Q5.Lower
open FiniteTable

theorem liftRows {A : BinaryFamily} {m : Nat} (hm : PeriodAtLeast32 (A m)) :
    LiftRows A m := by
  have R := higherData A m hm
  have h9 := Nat.le_of_lt (threshold_gt_nine A m hm)
  have j0 := act_from_low A m 1 0 2 1 h9 ((A 9).mul_one 1) (by decide) (by decide)
  have j1 := act_from_low A m 1 1 12 2 h9 (LowProducts.v1_2 (A 9)) (by decide) (by decide)
  have j2 := act_from_low A m 1 2 240 4 h9 (LowProducts.v1_4 (A 9)) (by decide) (by decide)
  have a30 := act_from_low A m 3 0 4 2 h9 ((A 9).mul_one 3) (by decide) (by decide)
  have a31 := act_from_low A m 3 1 8 3 h9 (LowProducts.v3_2 (A 9)) (by decide) (by decide)
  have a32 := act_from_low A m 3 2 464 4 h9 (LowProducts.v3_4 (A 9)) (by decide) (by decide)
  have a83 := act_from_low A m 8 3 496 4 h9 (LowProducts.v8_8 (A 9)) (by decide) (by decide)
  have a122 := act_from_low A m 12 2 464 4 h9 (LowProducts.v12_4 (A 9)) (by decide) (by decide)
  have a130 := act_from_low A m 13 0 14 1 h9 ((A 9).mul_one 13) (by decide) (by decide)
  have a151 := act_from_low A m 15 1 32 5 h9 (LowProducts.v15_2 (A 9)) (by decide) (by decide)
  have a132 : 9 ≤ act A m 13 2 := (le_act_iff A m 13 2 9 h9).mpr (LowProducts.v13_4 (A 9))
  have a124 : act A m 12 4 = act A m 7 2 := by
    simpa only [R.k1, j1, R.k2] using next_small A m 11 1 h9 (by decide)
  have a134 : act A m 13 4 = act A m 7 2 := by
    have eq : (A m).mul 12 1 = 13 := by
      have big : 512 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) h9
      rw [(A m).mul_one, Nat.mod_eq_of_lt (by omega)]
    rw [← eq, application_at A m 12 1 a122 j2, a124]
  exact ⟨h9, j0, j1, j2, a30, a31, a32, a83, R.k0, R.k1, R.k2, a130,
    Nat.lt_of_lt_of_le (by decide : 5 < 9) a132, a134, a151, R.mu_lower, R.mu_lt_five⟩

/-- The entire grid is moved by one action. In particular the actor
agreeing on the low rows is independent of the number of those rows. -/
theorem liftGrid {A : BinaryFamily} {m n s H : Nat} {t : Nat → Nat}
    (hm : PeriodAtLeast32 (A m)) (precision : LiftPrecision A m)
    (h0 : act A m H 0 = 0) (hlive : act A m H (act A m 9 3) < m)
    (grid : Grid A m n t) (start : t 0 = 0) (brk : t s = act A m H 1)
    (last : t n = act A m H 2) (hs : s ≤ n) : LiftData A m n s :=
  (liftRows hm).liftGridOfRows precision h0 hlive grid start brk last hs

end Q5Bounds.Q5.Lower

