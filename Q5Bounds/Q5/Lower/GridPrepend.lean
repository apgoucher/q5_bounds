import Q5Bounds.Compiler.Alignment
import Q5Bounds.Q5.Lower.AtlasLines
import Q5Bounds.Q5.Lower.GridBase

/-!
# Prepending a point to an interpolating grid

The old entries form a grid after transport. To handle all quadruples
beginning at the new entry, first interpolate the two middle entries and
then make the last image exact by application at a higher critical point.
-/

namespace Q5Bounds.Q5.Lower
open FiniteTable

variable {A : BinaryFamily} {m n : Nat} {x : Nat → Nat}

/-- A strict undershoot of the fourth point suffices. -/
theorem adjustLast {a b c d e : Nat}
    (ab : a < b) (bc : b < c) (dm : d < m)
    (sig : signature m e = a) (ea : act A m e a = b)
    (eb : act A m e b = c) (ec : act A m e c < d) :
    ∃ u, signature m u = a ∧ act A m u a = b ∧ act A m u b = c ∧ act A m u c = d := by
  let H := 2 ^ d - 2 ^ (act A m e c)
  have hit : signature m H = act A m e c ∧ act A m H (act A m e c) = d :=
    LaverWA0.MoveExactCutoffAction.exactHit A ec (Nat.le_of_lt dm)
  have cs : c < signature m H := by
    rw [hit.1]
    have := act_strict_below_cap A m e b c bc (Nat.lt_trans ec dm)
    rwa [eb] at this
  have ha := fixes_below_signature A m H a (Nat.lt_trans ab (Nat.lt_trans bc cs))
  have hb := fixes_below_signature A m H b (Nat.lt_trans bc cs)
  have hc := fixes_below_signature A m H c cs
  exact ⟨(A m).mul H e, by rw [signature_mul, sig, ha],
    (application_at A m H e ha ea).trans hb, (application_at A m H e hb eb).trans hc,
    (application_at A m H e hc rfl).trans hit.2⟩

theorem pushed_fixes_zero {R : Nat} (h : act A m R 0 = 1) (I : Nat) :
    act A m ((A m).mul R I) 0 = 0 := by
  apply fixes_below_signature
  rw [signature_mul]
  exact Nat.lt_of_lt_of_le (by rw [h]; decide : 0 < act A m R 0)
    (act_mono A m R (Nat.zero_le _))

namespace GridSeed

/-- The first row of the orbit acts on the entire old grid. The auxiliary
actor `D` agrees with `R` at 0 and 1 but reaches less far on its third step. -/
theorem pushGrid (g : GridSeed A m n x) (R D : Nat)
    (r0 : act A m R 0 = 1) (d0 : act A m D 0 = 1)
    (d1 : act A m D 1 = act A m R 1) (gap : act A m D (act A m R 1) < act A m R 2)
    (live : act A m R (x n) < m) :
    Grid A m (n+1) (fun i => if i = 0 then 0 else act A m R (x (i-1))) := by
  have im := g.toGrid.map R live
  have pos (j : Nat) : 0 < act A m R (x j) :=
    Nat.lt_of_lt_of_le (by rw [r0]; decide : 0 < act A m R 0) (act_mono A m R (Nat.zero_le _))
  refine ⟨?_, live, ?_⟩
  · intro i j ij jn
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => exact pos j
      | succ i => exact im.strict (Nat.lt_of_succ_lt_succ ij) (Nat.le_of_succ_le_succ jn)
  intro i j k l ij jk kl ln
  cases j with | zero => omega | succ j =>
  cases k with | zero => omega | succ k =>
  cases l with | zero => omega | succ l =>
  replace jk := Nat.lt_of_succ_lt_succ jk
  replace kl := Nat.lt_of_succ_lt_succ kl
  replace ln := Nat.le_of_succ_le_succ ln
  cases i with
  | succ i => exact im.four (Nat.lt_of_succ_lt_succ ij) jk kl ln
  | zero =>
    obtain ⟨I, i0, i1, i2⟩ := g.interp jk (Nat.lt_of_lt_of_le kl ln)
    let U := (A m).mul R I
    have u0 : act A m U 0 = 0 := pushed_fixes_zero r0 I
    have u1 : act A m U 1 = act A m R (x j) := application_at A m R I r0 i0
    have ub : act A m U (act A m R 1) = act A m R (x k) := by
      unfold U
      rw [act_application, i1]
    have u2 : act A m U (act A m R 2) < act A m R (x (k+1)) := by
      unfold U
      rw [act_application]
      exact act_strict_below_cap A m R _ _ i2 (im.live (by omega : k+1 ≤ n))
    have sd : signature m D = 0 := by
      by_cases h : signature m D = 0
      · exact h
      have := fixes_below_signature A m D 0 (by omega)
      omega
    refine adjustLast (a := 0) (b := act A m R (x j)) (c := act A m R (x k))
      (d := act A m R (x l)) (e := (A m).mul U D) (pos j) (im.strict jk (by omega))
      (im.live ln) ?_ ?_ ?_ ?_
    · rw [signature_mul, sd, u0]
    · exact (application_at A m U D u0 d0).trans u1
    · exact (application_at A m U D u1 d1).trans ub
    · have small := Nat.lt_of_lt_of_le u2 (im.mono kl ln)
      rw [application_at A m U D ub rfl]
      exact Nat.lt_trans (act_strict_below_cap A m U _ _ gap
        (Nat.lt_trans small (im.live ln))) small

/-- Prepare a truncated front grid for the two-step diagram. -/
theorem prepend (g : GridSeed A m n x) (_hn : 0 < n) (R : Nat)
    (zero : act A m R 0 = 1) (one : act A m R 1 = 2)
    (two : 4 < act A m R 2) (live : act A m R (x n) < m)
    (h0 : act A m 1 0 = 1) (h1 : act A m 1 1 = 2) (h2 : act A m 1 2 = 4) :
    Grid A m n (fun i => if i = 0 then 0 else act A m R (x (i-1))) :=
  (g.pushGrid R 1 zero h0 (h1.trans one.symm) (by rw [one, h2]; exact two) live).restrict
    (Nat.le_succ n)

end GridSeed
end Q5Bounds.Q5.Lower
