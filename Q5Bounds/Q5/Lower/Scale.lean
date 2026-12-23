import Q5Bounds.Q5.Lower.Atlas
import Q5Bounds.Q5.Lower.Lift

/-! # The scale actor for the two-row agreement construction -/

namespace Q5Bounds.Q5.Lower
open FiniteTable

variable {A : BinaryFamily} {m : Nat}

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

end Q5Bounds.Q5.Lower
