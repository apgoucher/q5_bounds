import Q5Bounds.Q5.Lower.AtlasConstants

namespace Q5Bounds.Q5.Lower
open FiniteTable

/-- Small table entries shared by the threshold and diagram constructions. -/
structure LiftRows (A : BinaryFamily) (m : Nat) : Prop where
  large : 9 ≤ m
  j0 : act A m 1 0 = 1
  j1 : act A m 1 1 = 2
  j2 : act A m 1 2 = 4
  k1 : act A m 11 1 = 4
  k2 : act A m 11 2 = act A m 7 2
  a130 : act A m 13 0 = 1
  a134 : act A m 13 4 = act A m 7 2

theorem liftRows {A : BinaryFamily} {m : Nat} (hm : PeriodAtLeast32 (A m)) :
    LiftRows A m := by
  have R := higherData A m hm
  have h9 := Nat.le_of_lt (threshold_gt_nine A m hm)
  have j0 := act_from_low A m 1 0 2 1 h9 ((A 9).mul_one 1) (by decide) (by decide)
  have j1 := act_from_low A m 1 1 12 2 h9 (LowProducts.v1_2 (A 9)) (by decide) (by decide)
  have j2 := act_from_low A m 1 2 240 4 h9 (LowProducts.v1_4 (A 9)) (by decide) (by decide)
  have a122 := act_from_low A m 12 2 464 4 h9 (LowProducts.v12_4 (A 9)) (by decide) (by decide)
  have a130 := act_from_low A m 13 0 14 1 h9 ((A 9).mul_one 13) (by decide) (by decide)
  have a124 : act A m 12 4 = act A m 7 2 := by
    simpa only [R.k1, j1, R.k2] using next_small A m 11 1 h9 (by decide)
  have a134 : act A m 13 4 = act A m 7 2 := by
    simpa only [a122, j2, a124] using next_small A m 12 2 h9 (by decide)
  exact ⟨h9, j0, j1, j2, R.k1, R.k2, a130, a134⟩

end Q5Bounds.Q5.Lower

