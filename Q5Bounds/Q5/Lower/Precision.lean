import Q5Bounds.Q5.Lower.AtlasConstants
import Q5Bounds.Q5.Lower.AtlasLines

/-! Precision for replacing row 11 by 8 * 3 in the lifted grid. -/

namespace Q5Bounds.Q5.Lower
open FiniteTable

/-- Compare two squares after transporting by the same actor e. -/
theorem precisionGap {A : BinaryFamily} {m : Nat} (hm : PeriodAtLeast32 (A m)) :
    act A m 11 5 < act A m 10 3 := by
  have hd := higherData A m hm
  have m9 := Nat.le_of_lt (threshold_gt_nine A m hm)
  have h9 := hd.mu_lower
  have kμ : act A m 11 (act A m 7 2) < m := by
    rw [hd.k_mu]
    exact Nat.lt_trans hd.six_lt_seven (Nat.lt_trans hd.seven_lt_eight
      (Nat.lt_trans hd.eight_lt_upper hd.upper_below))
  have j0 := act_from_low A m 1 0 2 1 m9 (LowProducts.v1_1 (A 9)) (by decide) (by decide)
  have j1 := act_from_low A m 1 1 12 2 m9 (LowProducts.v1_2 (A 9)) (by decide) (by decide)
  have j2 := act_from_low A m 1 2 240 4 m9 (LowProducts.v1_4 (A 9)) (by decide) (by decide)
  have j3 := act_from_low A m 1 3 256 8 m9 (LowProducts.v1_8 (A 9)) (by decide) (by decide)
  have p31 := act_from_low A m 3 1 8 3 m9 (LowProducts.v3_2 (A 9)) (by decide) (by decide)
  have b3 := act_from_low A m 12 3 480 5 m9 (LowProducts.v12_8 (A 9)) (by decide) (by decide)
  have n11 : (A m).mul 11 1 = 12 := mul_next_small A m 11 m9 (by decide)
  have s12 := signature_from_nine m 12 2 m9 (by decide) (by decide)
  let μ := act A m 7 2
  let C := (A m).mul 11 12
  let D := (A m).mul C 11
  let e := (A m).mul D 1
  let f := (A m).mul e 11
  let T := (A m).mul e 1
  have b2 : act A m 12 2 = 4 := by
    rw [← n11]; exact (application_at A m 11 1 hd.k0 j0).trans hd.k1
  have b4 : act A m 12 4 = μ := by
    rw [← n11]; exact (application_at A m 11 1 hd.k1 j1).trans hd.k2
  have bμ : act A m 12 μ = act A m 11 4 := by
    rw [← n11]; exact application_at A m 11 1 hd.k2 j2
  have cs : signature m C = μ := by unfold C; rw [signature_mul, s12, hd.k2]
  have fixC (x : Nat) (hx : x < μ) := fixes_below_signature A m C x (by rwa [cs])
  have d0 : act A m D 0 = 2 :=
    (application_at A m C 11 (fixC 0 (by omega)) hd.k0).trans (fixC 2 (by omega))
  have d1 : act A m D 1 = 4 :=
    (application_at A m C 11 (fixC 1 (by omega)) hd.k1).trans (fixC 4 (by omega))
  have d2 : act A m D 2 = act A m 11 4 :=
    (application_at A m C 11 (fixC 2 (by omega)) hd.k2).trans (application_at A m 11 12 hd.k2 b2)
  have d4 : act A m D 4 = act A m 11 μ :=
    (application_at A m C 11 (fixC 4 (by omega)) rfl).trans (application_at A m 11 12 rfl b4)
  have d3 : act A m D 3 = act A m 11 5 :=
    (application_at A m C 11 (fixC 3 (by omega)) rfl).trans (application_at A m 11 12 rfl b3)
  have d8 : act A m D 8 < m := by
    have eq := application_at A m C 11 (fixC 8 (by omega)) rfl
    unfold D
    rw [eq, show C = (A m).mul 11 12 from rfl, act_application]
    apply Nat.lt_of_le_of_lt (act_mono A m 11 (act_mono A m 12 (show 8 ≤ μ by omega)))
    rw [bμ]
    exact Nat.lt_trans hd.seven_lt_eight (Nat.lt_trans hd.eight_lt_upper hd.upper_below)
  have e2 : act A m e 2 = 4 := (application_at A m D 1 d0 j0).trans d1
  have ek5 : act A m e (act A m 11 5) < m := by
    unfold e
    rwa [application_at A m D 1 d3 j3]
  have eμ : act A m e μ < m := by
    have eq : act A m e (act A m 11 4) = act A m 11 μ :=
      (application_at A m D 1 d2 j2).trans d4
    exact Nat.lt_of_le_of_lt (act_mono A m e (Nat.le_of_lt hd.mu_lt_five)) (by rwa [eq])
  have eB : congruent m μ e 12 := by
    have eq := app_critical A m C 11
    rw [cs] at eq
    rw [← n11]
    exact congruent_mul A m eq (congruent_refl _ _ _)
  have eAt {i j} (ij : act A m 12 i = j) (hj : j < μ) : act A m e i = j := by
    exact (congruent_read A m (congruent_symm eB) (by rw [ij]; exact hj)).symm.trans ij
  have e3 := eAt b3 (by omega)
  have e1 : act A m e 1 = 1 :=
    eAt (fixes_below_signature A m 12 1 (by omega)) (by omega)
  have t1 : act A m T 1 = 4 := (application_at A m e 1 e1 j1).trans e2
  have t5 : act A m T 5 = act A m e 8 := application_at A m e 1 e3 j3
  have t2 : 5 ≤ act A m T 2 := by
    have hn := act_next A m T 1 (by rw [t1]; omega)
    rwa [t1] at hn
  have f4 : act A m f 4 = act A m e μ := application_at A m e 11 e2 hd.k2
  have f2 : act A m f 2 < act A m e μ := by
    rw [← f4]
    exact act_strict_below_cap A m f 2 4 (by decide) (by rwa [f4])
  have fsq : congruent m (act A m e μ) f ((A m).comp T T) := by
    have eq := congruent_transport A m hd.square e
    rwa [(A m).mul_comp] at eq
  have less : act A m e 5 < act A m f 2 := by
    rw [congruent_read A m fsq f2, act_composition]
    apply Nat.lt_of_lt_of_le _ (act_mono A m T t2)
    rw [t5]
    exact act_strict_below_cap A m e 5 8 (by decide)
      (Nat.lt_of_le_of_lt (act_mono A m e (by omega : 8 ≤ μ)) eμ)
  have fbig : act A m e (act A m 11 5) < act A m f (act A m f 2) := by
    have fe : act A m f (act A m e 5) = act A m e (act A m 11 5) := act_application A m e 11 5
    rw [← fe]
    exact Nat.le_trans (act_next A m f _ (by rwa [fe])) (act_mono A m f less)
  apply Nat.lt_of_not_ge
  intro bad
  have sq3 : congruent m 3 3 ((A m).comp 1 1) := by
    apply congruent_trans (b := 11) _ (congruent_lower hd.square (by omega))
    unfold congruent
    rw [Nat.min_eq_left (by omega)]
  have cmp := congruent_transport A m (congruent_transport A m sq3 10) e
  rw [(A m).mul_comp, mul_next_small A m 10 m9 (by decide), (A m).mul_comp] at cmp
  let L := (A m).mul e ((A m).mul 10 3)
  have l4 : act A m L 4 = act A m e (act A m 10 3) :=
    application_at A m e _ e2 (application_at A m 10 3 (ten_low A m hm).2.1 p31)
  have le := act_mono A m e bad
  have l2 := act_strict_below_cap A m L 2 4 (by decide) (by rw [l4]; omega)
  rw [l4] at l2
  have read := congruent_read A m cmp l2
  rw [act_composition] at read
  change act A m L 2 = act A m f (act A m f 2) at read
  omega

end Q5Bounds.Q5.Lower
