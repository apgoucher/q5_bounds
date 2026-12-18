-- The short initial line is adapted from hzyhhzy/laver-table-results,
-- LaverLowerBounds/ShortInitialization.lean.
import Q5Bounds.Q5.Lower.AtlasTerms

namespace Q5Bounds.FiniteTable

/-- A 16-line (0;1;K(4)), with K=j_11, entirely inside the finite cap. -/
theorem short_initial_line (family : BinaryFamily) (m : Nat)
    (hm : PeriodAtLeast32 (family m)) : Lined family m 0 16 1 (act family m 11 4) := by
  have h9 : 9 ≤ m := Nat.le_of_lt (threshold_gt_nine family m hm)
  have sig1 : signature m 1 = 0 := signature_from_nine m 1 0 h9 (by decide) (by decide)
  have sig2 : signature m 2 = 1 := signature_from_nine m 2 1 h9 (by decide) (by decide)
  have sig3 : signature m 3 = 0 := signature_from_nine m 3 0 h9 (by decide) (by decide)
  have p10 := act_from_low family m 1 0 2 1 h9 (LowProducts.v1_1 (family 9)) (by decide) (by decide)
  have p11 := act_from_low family m 1 1 12 2 h9 (LowProducts.v1_2 (family 9)) (by decide) (by decide)
  have p30 := act_from_low family m 3 0 4 2 h9 ((family 9).mul_one 3) (by decide) (by decide)
  have p32 := act_from_low family m 3 2 464 4 h9 (LowProducts.v3_4 (family 9)) (by decide) (by decide)
  have p21 : act family m 2 1 = 2 := by
    simpa only [p10, p11] using next_small family m 1 0 h9 (by decide)
  have p22 := act_from_low family m 2 2 304 4 h9 (LowProducts.v2_4 (family 9)) (by decide) (by decide)
  have k0 := act_from_low family m 11 0 12 2 h9 (LowProducts.v11_1 (family 9)) (by decide) (by decide)
  have k1 := act_from_low family m 11 1 496 4 h9 (LowProducts.v11_2 (family 9)) (by decide) (by decide)
  have one : Lined family m 0 1 1 2 :=
    .cons 1 sig1 p10 p11 (by decide) (.nil (by omega))
  have two : Lined family m 0 2 1 4 :=
    .cons 1 sig1 p10 p11 (by decide)
      (.cons 3 sig3 p30 p32 (by decide) (.nil (by omega)))
  have middle : Lined family m 1 1 2 4 :=
    .cons 2 sig2 p21 p22 (by decide) (.nil (by omega))
  have high := two.map 11 ((fanSeed family m hm).points.below (i := 5) (by decide))
  rw [k0, k1] at high
  have four := middle.multiply high (by decide : 1 < 2)
  have sixteen := one.multiply four (by decide : 0 < 1)
  exact sixteen

/-- Multiplication leaves the initial line in place. Track the tail
separately so that even after doubling its first vertex stays fixed. -/
theorem Lined.multiply_tail {A : BinaryFamily} {m r a x b c t u : Nat}
    (base : Lined A m r (t+1) a b) (tail : Lined A m r t x b)
    (higher : Lined A m a u b c) (hr : r < a) :
    Lined A m r ((t + 1) * 2^u - 1) x c := by
  induction higher generalizing t with
  | nil _ => simpa using tail
  | @cons n b d c owner hsig hstart hnext _ rest ih =>
    have hd := Nat.lt_of_le_of_lt rest.endpoints.1 rest.endpoints.2
    have hr' := fixes_below_signature A m owner r (by omega)
    have more := base.map owner (by omega : act A m owner b < m)
    rw [hr', hstart, hnext] at more
    have doubled : Lined A m r (t + (t + 1) + 1) a d := by
      rw [show t + (t + 1) + 1 = (t + 1) + (t + 1) by omega]
      exact base.append more
    have extended := ih doubled (tail.append more)
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    rw [show (t + (t + 1) + 1) * 2 ^ n = (t + 1) * 2 ^ n * 2 by
      rw [show t + (t + 1) + 1 = t + 1 + (t + 1) by omega, Nat.add_mul]
      omega] at extended
    exact extended

theorem entrance_actor (A : BinaryFamily) (m : Nat) (hm : PeriodAtLeast32 (A m)) :
    ∃ f, signature m f = 0 ∧ act A m f 0 = 4 ∧ act A m f 1 = theta A m 5 ∧
      act A m f (theta A m 5) = theta A m 6 := by
  let s := fanSeed A m hm
  have hd := s.termData
  exact ⟨s.f, hd.f_signature, hd.f0, hd.f1, hd.f5⟩

/-- Start with the link 4 → θ₅ at root 2. Each of the 16 links of the
image under f doubles the preceding line. Removing the original link
gives a line on [θ₅, θ₆], wholly above μ. -/
theorem entrance_line (A : BinaryFamily) (m : Nat) (hm : PeriodAtLeast32 (A m)) :
    Lined A m 2 65535 (theta A m 5) (theta A m 6) := by
  let s := fanSeed A m hm
  have hd := s.termData
  have h5 : theta A m 5 < m := s.points.below (i := 5) (by decide)
  have h6 : theta A m 6 < m := s.points.below (i := 6) (by decide)
  have h45 : 4 < theta A m 5 := s.points.strict (i := 3) (j := 5) (by decide) (by decide)
  have first : Lined A m 2 1 4 (theta A m 5) :=
    .cons s.e hd.e_signature hd.e2 hd.e3 h45 (.nil h5)
  obtain ⟨f, _, f0, f1, f5⟩ := entrance_actor A m hm
  have low : Lined A m 0 16 1 (theta A m 5) := short_initial_line A m hm
  have high := low.map f (by rwa [f5])
  rw [f0, f1, f5] at high
  exact Lined.multiply_tail (t := 0) first (.nil h5) high (by decide)

end Q5Bounds.FiniteTable
