import Q5Bounds.Q5.Lower.AtlasBase
import Q5Bounds.Q5.Lower.GridPrepend

/-! # Extending an interpolating grid

Each link of the line adds a point to the grid. Keeping an actor for
each adjacent pair lets the next extension interpolate nonadjacent pairs.
-/

namespace Q5Bounds.Q5.Lower
open FiniteTable

variable {A : BinaryFamily} {m n : Nat} {x : Nat → Nat}

local notation "f" => act A m

structure PreparedGrid (A : BinaryFamily) (m n : Nat) (x : Nat → Nat) : Prop
    extends GridSeed A m n x where
  adjacent : ∀ i, i < n → ∃ H, act A m H 0 = x i ∧ act A m H 1 = x (i+1)

theorem PreparedGrid.start (A : BinaryFamily) {m : Nat} (hm : 0 < m) :
    PreparedGrid A m 0 (fun _ => 0) where
  strict := by intros; omega
  cap := hm
  four := by intros; omega
  zero := rfl
  one := by intros; omega
  interp := by intros; omega
  adjacent := by intros; omega

theorem PreparedGrid.push (g : PreparedGrid A m n x) (R D : Nat)
    (r0 : f R 0 = 1) (d0 : f D 0 = 1) (d1 : f D 1 = f R 1)
    (wide : 2 < f R 1) (gap : f D (f R 1) < f R 2) (live : f R (x n) < m) :
    PreparedGrid A m (n+1) (fun i => if i = 0 then 0 else f R (x (i-1))) := by
  have first : f R (x 0) = 1 := by rw [g.zero, r0]
  have im := g.toGrid.map R live
  refine ⟨⟨g.toGridSeed.pushGrid R D r0 d0 d1 gap live, rfl, fun _ => first, ?_⟩, ?_⟩
  · intro i j ij jn
    cases j with | zero => omega | succ j =>
    replace jn := Nat.lt_of_succ_lt_succ jn
    cases i with
    | zero =>
      obtain ⟨H, h0, h1⟩ := g.adjacent j jn
      have up : f ((A m).mul R H) (f R 1) = f R (x (j+1)) := by
        rw [act_application, h1]
      have alive : f ((A m).mul R H) (f R 1) < m := by
        rw [up]
        exact im.live jn
      have bound := act_strict_below_cap A m ((A m).mul R H) 2 (f R 1) wide alive
      rw [up] at bound
      exact ⟨(A m).mul R H, pushed_fixes_zero r0 H, application_at A m R H r0 h0, bound⟩
    | succ i =>
      obtain ⟨H, h0, h1, h2⟩ := g.interp (Nat.lt_of_succ_lt_succ ij) jn
      refine ⟨(A m).comp R H, ?_, ?_, ?_⟩
      · exact (act_composition A m R H 0).trans (congrArg (f R) h0)
      · exact (act_composition A m R H 1).trans (congrArg (f R) h1)
      · rw [act_composition]
        exact act_strict_below_cap A m R _ _ h2 (im.live jn)
  · intro i hi
    cases i with
    | zero =>
      have cap := act_le A m R 1
      exact ⟨0, fixes_below_signature A m 0 0 (by rw [signature_zero]; omega),
        (fixes_below_signature A m 0 1 (by rw [signature_zero]; omega)).trans first.symm⟩
    | succ i =>
      obtain ⟨H, h0, h1⟩ := g.adjacent i (Nat.lt_of_succ_lt_succ hi)
      exact ⟨(A m).comp R H, (act_composition A m R H 0).trans (congrArg (f R) h0),
        (act_composition A m R H 1).trans (congrArg (f R) h1)⟩

end Q5Bounds.Q5.Lower
