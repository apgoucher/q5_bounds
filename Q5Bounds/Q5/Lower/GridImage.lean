import Q5Bounds.Q5.Lower.Growth

/-! Transport and restriction of interpolating four-point grids. -/

namespace Q5Bounds.Q5.Lower
open FiniteTable

variable {A : BinaryFamily} {m N : Nat} {x : Nat → Nat}

/-- Application transports the four-point orbits. Composition transports
the interpolating actors, whose inputs stay at 0, 1 and 2. -/
theorem GridSeed.image (g : GridSeed A m N x) (f : Nat)
    (f0 : act A m f 0 = 0) (f1 : act A m f 1 = 1)
    (live : act A m f (x N) < m) :
    GridSeed A m N (fun i => act A m f (x i)) := by
  have im := g.toGrid.map f live
  refine ⟨im, by rw [g.zero, f0], fun h => by rw [g.one h, f1], ?_⟩
  intro j k jk kn
  obtain ⟨u, u0, u1, u2⟩ := g.interp jk kn
  refine ⟨(A m).comp f u, ?_, ?_, ?_⟩
  · rw [act_composition, u0]
  · rw [act_composition, u1]
  · rw [act_composition]
    exact act_strict_below_cap A m f _ _ u2 (im.live kn)

theorem GridSeed.index_le (g : GridSeed A m N x) {i : Nat} (hi : i ≤ N) : i ≤ x i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    exact Nat.lt_of_le_of_lt (ih (Nat.le_of_succ_le hi)) (g.strict (Nat.lt_succ_self i) hi)

theorem GridSeed.trim (g : GridSeed A m N x) {i : Nat} (hi : i ≤ N) : GridSeed A m i x :=
  ⟨g.toGrid.restrict hi, g.zero, fun h => g.one (Nat.lt_of_lt_of_le h hi),
    fun jk ki => g.interp jk (Nat.lt_of_lt_of_le ki hi)⟩

end Q5Bounds.Q5.Lower
