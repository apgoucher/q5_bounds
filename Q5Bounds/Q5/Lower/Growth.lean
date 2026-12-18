import Q5Bounds.Q5.Lower.AtlasEntrance
import Q5Bounds.Q5.Lower.Scale
import Q5Bounds.Q5.Lower.Grid

/-! # Growing the reserve

An orbit on four consecutive points gives one link. Each successively
lower root can double its line once for every link of the preceding line.
The image of the result by E is once again a line critical at 2. -/

namespace Q5Bounds.Q5.Lower
open FiniteTable

variable {A : BinaryFamily} {m n s : Nat}

/-- The actor E raises a line from root 0 to root 2. This is the part
of the Atlas initial window required for one more use of the grid lemma. -/
theorem lineTransport (hm : PeriodAtLeast32 (A m)) :
    ∃ E, act A m E 0 = 2 ∧ act A m E 1 = theta A m 6 ∧
      act A m E (theta A m 6) < theta A m 7 := by
  let s := fanSeed A m hm
  let t := s.points.point
  have d := s.termData
  have fixC (i : Nat) (hi : i < 4) : act A m s.c (t i) = t i :=
    fixes_below_signature A m s.c _ (by rw [d.c_signature]; exact s.points.strict hi (by decide))
  have k (i : Nat) (hi : i ≤ 5) := s.K_image i hi
  have c6 : act A m s.c (t 6) = t 7 := by
    have a4 : act A m s.a (t 4) = t 6 := (application_at A m s.K s.K (k 2 (by decide))
      (k 2 (by decide))).trans (k 4 (by decide))
    have a5 : act A m s.a (t 5) = t 7 := (application_at A m s.K s.K (k 3 (by decide))
      (k 3 (by decide))).trans (k 5 (by decide))
    exact (application_at A m s.a s.b a4 d.b4).trans a5
  let B := (A m).mul s.c s.d
  let L := (A m).mul B 2
  have b1 : act A m B 1 = 4 :=
    (application_at A m s.c s.d (fixC 1 (by decide)) d.d1).trans (fixC 3 (by decide))
  have b2 : act A m B 2 = t 6 :=
    (application_at A m s.c s.d (fixC 2 (by decide)) d.d2).trans d.c5
  have b3 : act A m B 4 = t 7 :=
    (application_at A m s.c s.d (fixC 3 (by decide)) d.d3).trans c6
  have h := liftRows hm
  have a1 : act A m 2 1 = 2 := by
    simpa only [h.j0,h.j1] using next_small A m 1 0 h.large (by decide)
  have a2 := act_from_low A m 2 2 304 4 h.large (LowProducts.v2_4 (A 9)) (by decide) (by decide)
  have ls : signature m L = 4 := by
    unfold L
    rw [signature_mul, signature_from_nine m 2 1 h.large (by decide) (by decide), b1]
  have l4 : act A m L 4 = t 6 := (application_at A m B 2 b1 a1).trans b2
  have l6 : act A m L (t 6) = t 7 := (application_at A m B 2 b2 a2).trans b3
  have fixL (i : Nat) (hi : i < 4) := fixes_below_signature A m L i (by omega)
  refine ⟨(A m).mul L 11, (application_at A m L 11 (fixL 0 (by decide)) h.k0).trans
    (fixL 2 (by decide)), (application_at A m L 11 (fixL 1 (by decide)) h.k1).trans l4, ?_⟩
  change act A m ((A m).mul L 11) (t 6) < t 7
  rw [application_at A m L 11 l4 (show act A m 11 4 = t 5 from rfl), ← l6]
  exact act_strict_below_cap A m L _ _ (s.points.strict (by decide : 5 < 6) (by decide))
    (by rw [l6]; exact s.points.below (by decide))

/-- Move any suitable line into the second window. -/
theorem liftLowLine (hm : PeriodAtLeast32 (A m)) {b : Nat}
    (low : Lined A m 0 n 1 b) (hb : b ≤ theta A m 6) :
    ∃ y, GridSeed A m n y ∧ y n < act A m 9 3 := by
  have h := higherData A m hm
  obtain ⟨E, e0, e1, e6⟩ := lineTransport hm
  have upper := Nat.lt_of_le_of_lt (act_mono A m E hb) e6
  have live := Nat.lt_trans upper ((fanSeed A m hm).points.below (i := 7) (by decide))
  have line := low.map E live
  rw [e0, e1] at line
  obtain ⟨y, gy, hy⟩ := gridOfLine hm line (Nat.lt_trans h.mu_lt_five h.five_lt_six)
  exact ⟨y, gy, Nat.lt_trans hy (Nat.lt_trans upper (upperWindowData A m hm).c_nu)⟩

theorem diagramOfGrid (hm : PeriodAtLeast32 (A m)) {u : Nat}
    (grid : ∃ y, GridSeed A m u y ∧ y u < act A m 9 3) (hn : n ≤ u)
    (lo : 2 ≤ s) (hi : s < n) : LiftData A m n s := by
  obtain ⟨y, g, hy⟩ := grid
  have small := Nat.le_trans (g.mono hn le_rfl) (Nat.le_of_lt hy)
  have trimmed : GridSeed A m n y :=
    ⟨g.toGrid.restrict hn, g.zero, fun h => g.one (by omega),
      fun lt hk => g.interp lt (Nat.lt_of_lt_of_le hk hn)⟩
  exact scaleGrid hm trimmed small lo hi

end Q5Bounds.Q5.Lower
