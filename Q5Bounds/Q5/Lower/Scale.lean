import Q5Bounds.Q5.Lower.Atlas
import Q5Bounds.Q5.Lower.Precision
import Q5Bounds.Q5.Lower.Lift
import Q5Bounds.Q5.Lower.GridPrepend

/-! # Choosing a scale from an arbitrary interior break in the grid. -/

namespace Q5Bounds.Q5.Lower
open FiniteTable

variable {A : BinaryFamily} {m n s : Nat} {x : Nat → Nat}

theorem liftPrecision (hm : PeriodAtLeast32 (A m)) : LiftPrecision A m := by
  have h := higherData A m hm
  have u := upperWindowData A m hm
  have hm9 := Nat.le_of_lt (threshold_gt_nine A m hm)
  have h9 : congruent m 3 9 1 := by
    unfold congruent
    rw [Nat.min_eq_left (by omega)]
  have a := congruent_transport A m h9 9
  have b := congruent_transport A m h9 10
  have n1 : (A m).mul 1 1 = 2 := mul_next_small A m 1 hm9 (by decide)
  have n2 : (A m).mul 2 1 = 3 := mul_next_small A m 2 hm9 (by decide)
  have n8 : (A m).mul 8 1 = 9 := mul_next_small A m 8 hm9 (by decide)
  have n9 : (A m).mul 9 1 = 10 := mul_next_small A m 9 hm9 (by decide)
  have n10 : (A m).mul 10 1 = 11 := mul_next_small A m 10 hm9 (by decide)
  rw [n9] at a
  rw [n10] at b
  let v := act A m 9 3
  let ℓ := min v (act A m 10 3)
  have eq : (A m).mul 8 3 = (A m).mul ((A m).mul 9 9) 9 := by
    have e := (A m).mul_distrib 8 1 1
    rw [n1, n8] at e
    rw [← n2, (A m).mul_distrib 8 2 1, e, n8]
  have h6 : act A m 11 (act A m 7 2) < v :=
    by rw [h.k_mu]; exact Nat.lt_trans h.six_lt_seven u.c_nu
  have cap : v < m := Nat.lt_trans u.nu_eight (Nat.lt_trans h.eight_lt_upper h.upper_below)
  have lt := act_strict_below_cap A m 11 5 _ (by have := h.mu_lower; omega : 5 < act A m 7 2)
    (Nat.lt_trans h6 cap)
  refine ⟨_, ℓ, u.Xsquare, u.Xmu, ?_, Nat.lt_min.mpr ⟨Nat.lt_trans lt h6, precisionGap hm⟩,
    Nat.min_le_left _ _⟩
  rw [eq]
  exact congruent_trans (congruent_lower (congruent_mul A m a (congruent_refl _ _ 9))
    (Nat.min_le_left _ _)) (congruent_lower b (Nat.min_le_right _ _))

/-- An actor that makes room for the interpolation while keeping v interior. -/
theorem scaleActor (hm : PeriodAtLeast32 (A m)) :
    ∃ R, act A m R 0 = 1 ∧ act A m R 1 = 2 ∧ act A m 9 3 < act A m R 2 ∧
      act A m R (act A m 9 3) < m := by
  have h := higherData A m hm
  have l := liftRows hm
  have u := upperWindowData A m hm
  let μ := act A m 7 2
  let v := act A m 9 3
  let S := promoter A m
  let π := (A m).mul 11 2
  let F := (A m).mul S π
  let B := (A m).mul F 8
  let R := (A m).mul B 1
  have low := h.mu_lower
  have five : act A m 11 4 < v := Nat.lt_trans h.five_lt_six (Nat.lt_trans h.six_lt_seven u.c_nu)
  have μv := Nat.lt_trans h.mu_lt_five five
  have sig2 := signature_from_nine m 2 1 l.large (by decide) (by decide)
  have sig8 := signature_from_nine m 8 3 l.large (by decide) (by decide)
  have s2 := act_from_low A m 2 2 304 4 l.large (LowProducts.v2_4 (A 9)) (by decide) (by decide)
  have ps : signature m π = 4 := by unfold π; rw [signature_mul, sig2, h.k1]
  have s1 : act A m 2 1 = 2 := by simpa only [l.j0, l.j1] using next_small A m 1 0 l.large (by decide)
  have p4 : act A m π 4 = μ :=
    (application_at A m 11 2 h.k1 s1).trans h.k2
  have pμ : act A m π μ = act A m 11 4 := application_at A m 11 2 h.k2 s2
  have ss : signature m S = μ := u.S_signature
  have s4 : act A m S 4 = 4 := fixes_below_signature A m S _ (by rw [ss]; omega)
  have fs : signature m F = 4 := by unfold F; rw [signature_mul, ps, s4]
  have f3 : act A m F 3 = 3 := fixes_below_signature A m F _ (by omega)
  have f4 : act A m F 4 = v := (application_at A m S π s4 p4).trans u.S_first
  have fv : act A m F v < m := by
    have eq : act A m F v = act A m S (act A m 11 4) := application_at A m S π u.S_first pμ
    rw [eq]
    exact Nat.lt_of_le_of_lt (act_mono A m S (Nat.le_of_lt five))
      (by rw [show act A m S v = theta A m 8 from u.S_next]
          exact Nat.lt_trans h.eight_lt_upper h.upper_below)
  have bs : signature m B = 3 := by unfold B; rw [signature_mul, sig8, f3]
  have b3 : act A m B 3 = v := (application_at A m F 8 f3 l.a83).trans f4
  have bv : act A m B v < m := by
    unfold B
    rw [application_at A m F 8 f4 h.p84]
    exact Nat.lt_of_le_of_lt (act_mono A m F (Nat.le_of_lt μv)) fv
  have fixB (i) (hi : i < 3) := fixes_below_signature A m B i (by omega)
  refine ⟨R, (application_at A m B 1 (fixB 0 (by decide)) l.j0).trans (fixB 1 (by decide)),
    (application_at A m B 1 (fixB 1 (by decide)) l.j1).trans (fixB 2 (by decide)), ?_, ?_⟩
  · unfold R
    rw [application_at A m B 1 (fixB 2 (by decide)) l.j2, ← show act A m B 3 = act A m 9 3 from b3]
    exact act_strict_below_cap A m B 3 4 (by decide)
      (Nat.lt_of_le_of_lt (act_mono A m B (by omega : 4 ≤ v)) bv)
  · unfold R
    have j3 := act_from_low A m 1 3 256 8 l.large (LowProducts.v1_8 (A 9)) (by decide) (by decide)
    change act A m ((A m).mul B 1) v < m
    rw [application_at A m B 1 b3 j3]
    exact Nat.lt_of_le_of_lt (act_mono A m B (by omega : 8 ≤ v)) bv

/-- Choose the graph after the compiler has chosen the position s.
The reserve and the agreement interval belong to one grid. -/
theorem scaleGrid (hm : PeriodAtLeast32 (A m)) (g : GridSeed A m n x)
    (small : x n ≤ act A m 9 3) (lo : 2 ≤ s) (hi : s < n) : LiftData A m n s := by
  obtain ⟨R, r0, r1, r2, rv⟩ := scaleActor hm
  have low := liftRows hm
  have big : 4 < act A m R 2 := by
    have μ := low.lower
    have v := (upperWindowData A m hm).c_nu
    have five := low.mu_lt
    have six := (higherData A m hm).five_lt_six
    have seven := (higherData A m hm).six_lt_seven
    change act A m 11 (act A m 11 4) < act A m 9 3 at v
    omega
  have live := Nat.lt_of_le_of_lt (act_mono A m R small) rv
  have grid := g.prepend (by omega) R r0 r1 big live low.j0 low.j1 low.j2
  obtain ⟨I,i0,i1,i2⟩ := g.interp (j := s-1) (k := n-1) (by omega) (by omega)
  let H := (A m).mul R I
  have h0 : act A m H 0 = 0 := by
    apply fixes_below_signature
    unfold H
    rw [signature_mul]
    exact Nat.lt_of_lt_of_le (by rw [r0]; decide : 0 < act A m R 0)
      (act_mono A m R (Nat.zero_le _))
  have hl : act A m H (act A m 9 3) < m := by
    apply Nat.lt_of_le_of_lt (act_mono A m H (Nat.le_of_lt r2))
    unfold H
    rw [act_application]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at i2
    exact Nat.lt_of_le_of_lt (act_mono A m R (Nat.le_of_lt i2)) live
  refine liftGrid hm (liftPrecision hm) h0 hl grid rfl ?_ ?_ (Nat.le_of_lt hi)
  · rw [if_neg (by omega : s ≠ 0)]
    exact (application_at A m R I r0 i0).symm
  · rw [if_neg (by omega : n ≠ 0)]
    exact (application_at A m R I r1 i1).symm

end Q5Bounds.Q5.Lower
