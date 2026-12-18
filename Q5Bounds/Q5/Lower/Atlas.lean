-- Adapted from hzyhhzy/laver-table-results, LaverLowerBounds/{FinitePointChain,
-- FanSeed,UpperWindow}.lean.
import Q5Bounds.Q5.Lower.AtlasConstants

namespace Q5Bounds.FiniteTable

/-- A strictly increasing list of integer critical-point indices, including
its final endpoint. Values outside 0..length are unused. -/
structure PointChain (cap length : Nat) where
  point : Nat → Nat
  strict : ∀ {i j}, i < j → j ≤ length → point i < point j
  bounded : point length < cap

namespace PointChain

variable {cap length : Nat}

def ofAdjacent (point : Nat → Nat) (step : ∀ i, i < length → point i < point (i + 1))
    (bound : point length < cap) : PointChain cap length where
  point := point
  strict := by
    intro i j hij hj
    induction j generalizing i with
    | zero => omega
    | succ j ih =>
        have hs := step j (by omega)
        by_cases he : i = j
        · subst i; exact hs
        · exact Nat.lt_trans (ih (by omega) (by omega)) hs
  bounded := bound

theorem mono (a : PointChain cap length) {i j : Nat} (hij : i ≤ j) (hj : j ≤ length) :
    a.point i ≤ a.point j := by
  rcases Nat.eq_or_lt_of_le hij with he | he
  · simp only [he, Nat.le_refl]
  · exact Nat.le_of_lt (a.strict he hj)

theorem below (a : PointChain cap length) {i : Nat} (hi : i ≤ length) :
    a.point i < cap := Nat.lt_of_le_of_lt (a.mono hi (Nat.le_refl _)) a.bounded

end PointChain

/-- Named finite seed data; the construction below supplies every field from
the threshold hypothesis. The indices are positions in the theta chain. -/
structure FanSeed (family : BinaryFamily) (m : Nat) where
  points : PointChain m 8
  j : Nat
  K : Nat
  zero : points.point 0 = 0
  one : points.point 1 = 1
  j_signature : signature m j = points.point 0
  K_signature : signature m K = points.point 0
  j_image : ∀ i, i ≤ 2 → act family m j (points.point i) = points.point (i + 1)
  K_image : ∀ i, i ≤ 5 → act family m K (points.point i) = points.point (i + 2)
  square : congruent m (points.point 4) K ((family m).comp j j)

def theta (family : BinaryFamily) (m : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => act family m 7 2
  | 5 => act family m 11 4
  | 6 => act family m 10 4
  | 7 => act family m 11 (act family m 11 4)
  | _ => act family m 9 4

def fanSeed (family : BinaryFamily) (m : Nat) (hm : PeriodAtLeast32 (family m)) : FanSeed family m := by
  have hd := higherData family m hm
  have h9 : 9 ≤ m := Nat.le_of_lt (threshold_gt_nine family m hm)
  have hadj : ∀ i, i < 8 → theta family m i < theta family m (i + 1) := by
    intro i hi
    match i with
    | 0 => change 0 < 1; decide
    | 1 => change 1 < 2; decide
    | 2 => change 2 < 4; decide
    | 3 => exact Nat.lt_of_lt_of_le (by decide : 4 < 9) hd.mu_lower
    | 4 => exact hd.mu_lt_five
    | 5 => exact hd.five_lt_six
    | 6 => exact hd.six_lt_seven
    | 7 => exact hd.seven_lt_eight
    | n + 8 => omega
  let points : PointChain m 8 := PointChain.ofAdjacent (theta family m) hadj
    (Nat.lt_trans hd.eight_lt_upper hd.upper_below)
  refine ⟨points, 1, 11, rfl, rfl, ?_, ?_, ?_, ?_, hd.square⟩
  · exact signature_from_nine m 1 0 h9 (by decide) (by decide)
  · exact signature_from_nine m 11 0 h9 (by decide) (by decide)
  · intro i hi
    match i with
    | 0 => exact act_from_low family m 1 0 2 1 h9 (LowProducts.v1_1 (family 9)) (by decide) (by decide)
    | 1 => exact act_from_low family m 1 1 12 2 h9 (LowProducts.v1_2 (family 9)) (by decide) (by decide)
    | 2 => exact act_from_low family m 1 2 240 4 h9 (LowProducts.v1_4 (family 9)) (by decide) (by decide)
    | n + 3 => omega
  · intro i hi
    match i with
    | 0 => exact hd.k0
    | 1 => exact hd.k1
    | 2 => exact hd.k2
    | 3 => rfl
    | 4 => exact hd.k_mu
    | 5 => rfl
    | n + 6 => omega

def promoter (family : BinaryFamily) (m : Nat) : Nat := (family m).mul 9 4

structure UpperWindowData (family : BinaryFamily) (m : Nat) : Prop where
  Xmu : act family m ((family m).mul ((family m).mul 9 3) 1) (act family m 7 2) = act family m 9 3
  Xsquare : congruent m (act family m 9 3) ((family m).mul ((family m).mul 9 3) 1)
    ((family m).comp 11 11)
  c_nu : theta family m 7 < act family m 9 3
  nu_eight : act family m 9 3 < theta family m 8
  S_signature : signature m (promoter family m) = theta family m 4
  S_first : act family m (promoter family m) (theta family m 4) = act family m 9 3
  S_next : act family m (promoter family m) (act family m 9 3) = theta family m 8

/-- The strict upper feedback window, including the nontrivial c<j9(3) guard. -/
theorem upperWindowData (family : BinaryFamily) (m : Nat) (hm : PeriodAtLeast32 (family m)) :
    UpperWindowData family m := by
  have hd := higherData family m hm
  have h9 : 9 ≤ m := Nat.le_of_lt (threshold_gt_nine family m hm)
  have n1 := mul_next_small family m 1 h9 (by decide)
  have n2 := mul_next_small family m 2 h9 (by decide)
  have n9 := mul_next_small family m 9 h9 (by decide)
  have n10 := mul_next_small family m 10 h9 (by decide)
  have p11 := act_from_low family m 1 1 12 2 h9 (LowProducts.v1_2 (family 9)) (by decide) (by decide)
  have p12 := act_from_low family m 1 2 240 4 h9 (LowProducts.v1_4 (family 9)) (by decide) (by decide)
  have p31 := act_from_low family m 3 1 8 3 h9 (LowProducts.v3_2 (family 9)) (by decide) (by decide)
  have p42 := act_from_low family m 4 2 8 3 h9 (LowProducts.v4_4 (family 9)) (by decide) (by decide)
  have p43 := act_from_low family m 4 3 496 4 h9 (LowProducts.v4_8 (family 9)) (by decide) (by decide)
  have p91 := act_from_low family m 9 1 508 2 h9 (LowProducts.v9_2 (family 9)) (by decide) (by decide)
  obtain ⟨sig10, ten1, ten2⟩ := ten_low family m hm
  have p92 : act family m 9 2 = act family m 7 2 := by
    have he := next_small family m 9 1 h9 (by decide)
    rw [p91, p11, ten2] at he
    exact he.symm
  have tenMu : act family m 10 (act family m 7 2) = act family m 9 4 := by
    have he := next_small family m 9 2 h9 (by decide)
    simpa only [p92, p12] using he
  let V := (family m).mul 10 10
  let A := (family m).mul 9 3
  let B := (family m).mul V 1
  let Q := (family m).mul 10 11
  have Veq : V = (family m).mul 9 2 := by
    have he := (family m).mul_distrib 9 1 1
    rw [n1, n9] at he
    exact he.symm
  have Aeq : A = (family m).mul V 10 := by
    have he := (family m).mul_distrib 9 2 1
    rw [n2, n9, ← Veq] at he
    exact he
  have QV : Q = (family m).mul V 11 := by
    have he := (family m).mul_distrib 10 10 1
    rw [n10] at he
    exact he
  have Qeq : Q = (family m).mul A B := by
    have he := (family m).mul_distrib V 10 1
    rw [n10, ← Aeq, ← QV] at he
    exact he
  have Vsig : signature m V = 2 := by dsimp [V]; rw [signature_mul, sig10, ten1]
  have V1 : act family m V 1 = 1 := fixes_below_signature family m V 1 (by rw [Vsig]; decide)
  have V2 : act family m V 2 = act family m 7 2 :=
    (application_at family m 10 10 ten1 ten1).trans ten2
  have A1 : act family m A 1 = act family m 7 2 := by
    rw [Aeq]
    exact (application_at family m V 10 V1 ten1).trans V2
  have A2 : act family m A 2 = act family m 9 3 := application_at family m 9 3 p91 p31
  have Bcong : congruent m 2 B 1 := by
    have he := app_critical family m V 1
    rwa [Vsig] at he
  have Qcong : congruent m (act family m 9 3) Q ((family m).mul A 1) := by
    have he := congruent_transport family m Bcong A
    rwa [A2, ← Qeq] at he
  have nuEight : act family m 9 3 < act family m 9 4 :=
    act_strict_below_cap family m 9 3 4 (by decide) (Nat.lt_trans hd.eight_lt_upper hd.upper_below)
  have nuCap : act family m 9 3 < m := Nat.lt_trans nuEight (Nat.lt_trans hd.eight_lt_upper hd.upper_below)
  have AjMu : act family m ((family m).mul A 1) (act family m 7 2) = act family m 9 3 :=
    (application_at family m A 1 A1 p11).trans A2
  have Aj4 : act family m ((family m).mul A 1) 4 < act family m 9 3 := by
    have he := act_strict_below_cap family m ((family m).mul A 1) 4 (act family m 7 2)
      (by have := hd.mu_lower; omega) (by rw [AjMu]; exact nuCap)
    rwa [AjMu] at he
  have Q4nu : act family m Q 4 < act family m 9 3 := by
    have he := congruent_read family m (congruent_symm Qcong) Aj4
    omega
  have Qsquare : congruent m (act family m 9 4) Q ((family m).comp 11 11) := by
    have he := congruent_transport family m hd.square 10
    simpa only [tenMu, (family m).mul_comp, n10] using he
  have comp4 : act family m ((family m).comp 11 11) 4 = theta family m 7 := act_composition family m 11 11 4
  have Q4 : act family m Q 4 = theta family m 7 := by
    have he := congruent_read family m (congruent_symm Qsquare) (by rw [comp4]; exact hd.seven_lt_eight)
    rw [comp4] at he
    exact he.symm
  have sig4 : signature m 4 = 2 := signature_from_nine m 4 2 h9 (by decide) (by decide)
  have Xsquare := congruent_trans (congruent_symm Qcong)
    (congruent_lower Qsquare (Nat.le_of_lt nuEight))
  refine ⟨AjMu, Xsquare, by rw [← Q4]; exact Q4nu, nuEight, ?_, ?_, ?_⟩
  · change signature m ((family m).mul 9 4) = act family m 7 2
    rw [signature_mul, sig4, p92]
  · exact application_at family m 9 4 p92 p42
  · exact application_at family m 9 4 rfl p43

end Q5Bounds.FiniteTable
