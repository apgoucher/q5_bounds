-- Adapted from hzyhhzy/laver-table-results, LaverLowerBounds/ShortInitialization.lean
-- and the two-superhuge construction.
import Q5Bounds.Q5.Lower.AtlasTerms
import Q5Bounds.Q5.Lower.Lift

namespace Q5Bounds.FiniteTable

/-- Two links become eight by mapping along 13, then 2048 by mapping
along (11 ⋆ 3) ⋆ 1. The last point is strictly below θ₅ = 11[4]. -/
theorem short_initial_line (A : BinaryFamily) (m : Nat) (hm : PeriodAtLeast32 (A m)) :
    Lined A m 0 2048 1 (act A m 11 3) := by
  have l := Q5.Lower.liftRows hm
  have sig1 := signature_from_nine m 1 0 l.large (by decide) (by decide)
  have sig3 := signature_from_nine m 3 0 l.large (by decide) (by decide)
  have h9 := l.large
  have two : Lined A m 0 2 1 4 :=
    .cons 1 sig1 l.j0 l.j1 (by decide)
      (.cons 3 sig3 l.a30 l.a32 (by decide) (.nil (by omega)))
  have h5 : act A m 11 4 < m := (fanSeed A m hm).points.below (i := 5) (by decide)
  have a131 := act_from_low A m 13 1 496 4 h9 (LowProducts.v13_2 (A 9)) (by decide) (by decide)
  have mid := two.map 13 (by rw [l.a134]; exact Nat.lt_trans l.mu_lt h5)
  rw [l.a130, a131, l.a134] at mid
  have eight : Lined A m 0 8 1 (act A m 7 2) := two.multiply mid (by decide)
  let F := (A m).mul 11 3
  have sigF : signature m F = 2 := by unfold F; rw [signature_mul, sig3, l.k0]
  have f0 := fixes_below_signature A m F 0 (by omega)
  have f1 := fixes_below_signature A m F 1 (by omega)
  have f2 : act A m F 2 = act A m 7 2 := (application_at A m 11 3 l.k0 l.a30).trans l.k2
  have f4 := application_at A m 11 3 l.k1 l.a31
  have w0 := (application_at A m F 1 f0 l.j0).trans f1
  have w1 := (application_at A m F 1 f1 l.j1).trans f2
  have w2 := (application_at A m F 1 f2 l.j2).trans f4
  have high := eight.map ((A m).mul F 1) (by
    rw [w2]
    exact Nat.lt_trans (act_strict_below_cap A m 11 3 4 (by decide) h5) h5)
  rw [w0,w1,w2] at high
  exact eight.multiply high (by decide : 0 < 1)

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

set_option exponentiation.threshold 2048 in
/-- Each link of the image under f doubles the preceding line. Removing
the original link 4 → θ₅ leaves 2^2048-1 links above μ and below θ₆. -/
theorem entrance_line (A : BinaryFamily) (m : Nat) (hm : PeriodAtLeast32 (A m)) :
    ∃ y, Lined A m 2 (1 * 2^2048-1) (theta A m 5) y ∧ y < theta A m 6 := by
  let s := fanSeed A m hm
  have hd := s.termData
  have h5 : theta A m 5 < m := s.points.below (i := 5) (by decide)
  have h6 : theta A m 6 < m := s.points.below (i := 6) (by decide)
  have h45 : 4 < theta A m 5 := s.points.strict (i := 3) (j := 5) (by decide) (by decide)
  have first : Lined A m 2 1 4 (theta A m 5) :=
    .cons s.e hd.e_signature hd.e2 hd.e3 h45 (.nil h5)
  let f := s.f
  have f0 : act A m f 0 = 4 := hd.f0
  have f1 : act A m f 1 = theta A m 5 := hd.f1
  have f5 : act A m f (theta A m 5) = theta A m 6 := hd.f5
  have low := short_initial_line A m hm
  have less : act A m 11 3 < theta A m 5 := act_strict_below_cap A m 11 3 4 (by decide) h5
  have upper := act_strict_below_cap A m f _ _ less (by rw [f5]; exact h6)
  rw [f5] at upper
  have high := low.map f (Nat.lt_trans upper h6)
  rw [f0, f1] at high
  exact ⟨_, Lined.multiply_tail (t := 0) first (.nil h5) high (by decide), upper⟩

end Q5Bounds.FiniteTable
