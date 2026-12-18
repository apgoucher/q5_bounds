import Q5Bounds.Tables.Actions

/-!
# Four-point grids

A grid with last index `n` stores increasing indices below the cap. Every
four of them lie on an actual critical orbit in the current finite table.
A seed also interpolates any pair followed by at least one further point.
-/

namespace Q5Bounds.Q5.Lower
open FiniteTable

structure Grid (A : BinaryFamily) (m n : Nat) (x : Nat → Nat) : Prop where
  strict : ∀ {i j}, i < j → j ≤ n → x i < x j
  cap : x n < m
  four : ∀ {i j k l}, i < j → j < k → k < l → l ≤ n →
    ∃ e, signature m e = x i ∧ act A m e (x i) = x j ∧
      act A m e (x j) = x k ∧ act A m e (x k) = x l

structure GridSeed (A : BinaryFamily) (m n : Nat) (x : Nat → Nat) : Prop
    extends Grid A m n x where
  zero : x 0 = 0
  one : 0 < n → x 1 = 1
  interp : ∀ {j k}, j < k → k < n →
    ∃ I, act A m I 0 = x j ∧ act A m I 1 = x k ∧ act A m I 2 < x (k+1)

namespace Grid

variable {A : BinaryFamily} {m n : Nat} {x : Nat → Nat}

theorem mono (g : Grid A m n x) {i j} (ij : i ≤ j) (jn : j ≤ n) : x i ≤ x j := by
  rcases Nat.eq_or_lt_of_le ij with rfl | lt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (g.strict lt jn)

theorem live (g : Grid A m n x) {i} (hi : i ≤ n) : x i < m :=
  Nat.lt_of_le_of_lt (g.mono hi (Nat.le_refl _)) g.cap

theorem restrict (g : Grid A m n x) {k : Nat} (hk : k ≤ n) : Grid A m k x where
  strict ij jk := g.strict ij (Nat.le_trans jk hk)
  cap := g.live hk
  four ij jl lt tk := g.four ij jl lt (Nat.le_trans tk hk)

/-- Any increasing selection of entries is a grid. -/
theorem select (g : Grid A m n x) {k : Nat} (f : Nat → Nat)
    (inc : ∀ {i j}, i < j → j ≤ k → f i < f j) (hk : f k ≤ n) :
    Grid A m k (fun i => x (f i)) := by
  have bnd {j} (hj : j ≤ k) : f j ≤ n := by
    rcases Nat.eq_or_lt_of_le hj with rfl | lt
    · exact hk
    · exact Nat.le_trans (Nat.le_of_lt (inc lt (Nat.le_refl _))) hk
  refine ⟨fun ij jk => g.strict (inc ij jk) (bnd jk), g.live hk, ?_⟩
  intro i j l t ij jl lt tk
  exact g.four (inc ij (by omega)) (inc jl (by omega)) (inc lt tk) (bnd tk)

/-- Apply the same actor to every grid entry and to each orbit witness. -/
theorem map (g : Grid A m n x) (a : Nat) (ha : act A m a (x n) < m) :
    Grid A m n (fun i => act A m a (x i)) := by
  refine ⟨?_, ha, ?_⟩
  · intro i j ij jn
    exact act_strict_below_cap A m a _ _ (g.strict ij jn)
      (Nat.lt_of_le_of_lt (act_mono A m a (g.mono jn (Nat.le_refl _))) ha)
  · intro i j k l ij jk kl ln
    obtain ⟨e, sig, h0, h1, h2⟩ := g.four ij jk kl ln
    exact ⟨(A m).mul a e, by rw [signature_mul, sig], by rw [act_application, h0],
      by rw [act_application, h1], by rw [act_application, h2]⟩

end Grid

end Q5Bounds.Q5.Lower
