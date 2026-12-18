import Q5Bounds.Q5.Lower.GridPrepend
import Q5Bounds.Q5.Lower.AtlasConstants

/-!
# Interpolating grids from a line of actors critical at 2

Consume links in increasing order of their endpoints. Each link wraps the
grid produced so far. We keep an actor for every adjacent pair to derive
the stronger, nonadjacent interpolation property of the next grid.
-/

namespace Q5Bounds.Q5.Lower
open FiniteTable

variable {A : BinaryFamily} {m n a b c : Nat} {x : Nat → Nat}

local notation "f" => act A m

private structure Prepared (A : BinaryFamily) (m n : Nat) (x : Nat → Nat) : Prop
    extends GridSeed A m n x where
  adjacent : ∀ i, i < n → ∃ H, act A m H 0 = x i ∧ act A m H 1 = x (i+1)

private theorem start (A : BinaryFamily) {m : Nat} (hm : 0 < m) :
    Prepared A m 0 (fun _ => 0) where
  strict := by intros; omega
  cap := hm
  four := by intros; omega
  zero := rfl
  one := by intros; omega
  interp := by intros; omega
  adjacent := by intros; omega

private theorem Prepared.push (g : Prepared A m n x) (R D : Nat)
    (r0 : f R 0 = 1) (d0 : f D 0 = 1) (d1 : f D 1 = f R 1)
    (wide : 2 < f R 1) (gap : f D (f R 1) < f R 2) (live : f R (x n) < m) :
    Prepared A m (n+1) (fun i => if i = 0 then 0 else f R (x (i-1))) := by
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

/-- A congruent substitute for `1` can be used in the right argument
whenever the input lies strictly before the common image of 1. -/
private theorem readBefore (S D : Nat) (hD : congruent m 2 D 1)
    (h1 : f 1 1 = 2) (hS : f S 1 = a) (ha : b < a) (cap : f S 2 < m) :
    f ((A m).mul S D) b < f S 2 := by
  have hit := application_at A m S 1 hS h1
  have lt := act_strict_below_cap A m ((A m).mul S 1) b a ha (by rw [hit]; exact cap)
  rw [hit] at lt
  rw [← congruent_read A m (congruent_transport A m (congruent_symm hD) S) lt]
  exact lt

/-- The two congruence readings give
`Q(4) < (Q*10)(2) < (Q*9)(2)`. All comparisons occur below saturation. -/
private theorem Prepared.extend (g : Prepared A m n x) (hm : PeriodAtLeast32 (A m))
    (Q : Nat) (sig : signature m Q = 2) (startQ : f Q 2 = a)
    (nextQ : f Q a = b) (ha : f 7 2 < a) (hb : b < m) (hx : x n < a) :
    ∃ y, Prepared A m (n+1) y ∧ y (n+1) < b := by
  have h9 : 9 ≤ m := Nat.le_of_lt (threshold_gt_nine A m hm)
  have μ := low_mu A m h9
  have j0 := act_from_low A m 1 0 2 1 h9 (LowProducts.v1_1 (A 9)) (by decide) (by decide)
  have j1 := act_from_low A m 1 1 12 2 h9 (LowProducts.v1_2 (A 9)) (by decide) (by decide)
  have j2 := act_from_low A m 1 2 240 4 h9 (LowProducts.v1_4 (A 9)) (by decide) (by decide)
  have nine0 := act_from_low A m 9 0 10 1 h9
    ((A 9).mul_one 9) (by decide) (by decide)
  have nine1 := act_from_low A m 9 1 508 2 h9 (LowProducts.v9_2 (A 9)) (by decide) (by decide)
  obtain ⟨_, ten1, ten2⟩ := ten_low A m hm
  have nine2 : f 9 2 = f 7 2 := by
    have he := next_small A m 9 1 h9 (by decide)
    rw [nine1, j1, ten2] at he
    exact he.symm
  let D := (A m).mul Q 1
  let R := (A m).mul Q 9
  let T := (A m).mul Q 10
  have q0 := fixes_below_signature A m Q 0 (by omega)
  have q1 := fixes_below_signature A m Q 1 (by omega)
  have d0 : f D 0 = 1 := (application_at A m Q 1 q0 j0).trans q1
  have d1 : f D 1 = a := (application_at A m Q 1 q1 j1).trans startQ
  have r0 : f R 0 = 1 := (application_at A m Q 9 q0 nine0).trans q1
  have r1 : f R 1 = a := (application_at A m Q 9 q1 nine1).trans startQ
  have t1 : f T 1 = a := (application_at A m Q 10 q1 ten1).trans startQ
  have rbound : f R a < b := by
    unfold R
    rw [application_at A m Q 9 startQ nine2]
    have lt := act_strict_below_cap A m Q _ _ ha (by rw [nextQ]; exact hb)
    rwa [nextQ] at lt
  have live : f R (x n) < b := Nat.lt_of_le_of_lt (act_mono A m R (Nat.le_of_lt hx)) rbound
  have rcap : f R 2 < m :=
    Nat.lt_of_le_of_lt (act_mono A m R (by omega : 2 ≤ a)) (Nat.lt_trans rbound hb)
  have hd : congruent m 2 D 1 := by
    have h := app_critical A m Q 1
    rwa [sig] at h
  have tlt : f T 2 < f R 2 := by
    have h := readBefore R D hd j1 r1 (by omega : 2 < a) rcap
    unfold R D at h
    rw [← (A m).mul_distrib, mul_next_small A m 9 h9 (by decide)] at h
    exact h
  have dlt : f D (f R 1) < f T 2 := by
    have h := readBefore T D hd j1 t1 (by omega : 1 < a) (Nat.lt_trans tlt rcap)
    unfold T D at h
    rw [← (A m).mul_distrib, mul_next_small A m 10 h9 (by decide),
        application_at A m Q 11 q1 (higherData A m hm).k1] at h
    unfold D
    rw [r1, application_at A m Q 1 startQ j2]
    exact h
  exact ⟨_, g.push R D r0 d0 (d1.trans r1.symm) (by omega) (Nat.lt_trans dlt tlt)
    (Nat.lt_trans live hb), live⟩

private theorem buildGrid {k : Nat} (hm : PeriodAtLeast32 (A m))
    (line : Lined A m 2 k a b) (ha : f 7 2 < a)
    (g : Prepared A m n x) (hx : x n < a) :
    ∃ y, Prepared A m (n+k) y ∧ y (n+k) < b := by
  induction line generalizing n x with
  | nil _ => exact ⟨x, g, hx⟩
  | @cons k a b c Q sig startQ nextQ ab tail ih =>
    have hb := Nat.lt_of_le_of_lt tail.endpoints.1 tail.endpoints.2
    obtain ⟨y, gy, hy⟩ := g.extend hm Q sig startQ nextQ ha hb hx
    rw [show n + (k+1) = n+1+k by omega]
    exact ih (Nat.lt_trans ha ab) gy hy

/-- The line is consumed one link at a time. Its lower endpoint exceeds
`7(2)`, and its upper endpoint bounds the entire resulting grid strictly. -/
theorem gridOfLine (hm : PeriodAtLeast32 (A m)) (line : Lined A m 2 n a b)
    (ha : f 7 2 < a) : ∃ x, GridSeed A m n x ∧ x n < b := by
  have pos := threshold_gt_nine A m hm
  obtain ⟨x, g, hx⟩ := buildGrid hm line ha (start A (m := m) (by omega)) (by omega)
  rw [Nat.zero_add] at g hx
  exact ⟨x, g.toGridSeed, hx⟩

end Q5Bounds.Q5.Lower
