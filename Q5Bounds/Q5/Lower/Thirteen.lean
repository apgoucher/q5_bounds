import Q5Bounds.Q5.Lower.Two.Small
import Q5Bounds.Q5.Index
import Mathlib.Order.Bounds.Basic

/-! # The order-17 cell at row 13, column 4

The threshold argument of hzy (two-superhuge) uses this cell to identify
the intermediate index q₁₃(17). We obtain it by reverse induction on the
low byte, using the dyadic segments already proved in AtlasDyadic.
-/
namespace Q5Bounds.FiniteTable.Thirteen
open LowProducts

private theorem grow (F : BinaryFamily) (a e : Nat) (nz : (F 17).mul a e % 256 ≠ 0) :
    a % 256 < (F 17).mul a e % 256 := by
  have h := (F 8).row_grows (a := a % 2^8) (b := e) (Nat.mod_lt _ (by decide))
  rw [(F 8).mul_mod_left, ← (F 17).projection (F 8) (Nat.pow_dvd_pow 2 (by decide : 8 ≤ 17))] at h
  exact h.resolve_left nz

/-- For a low byte ending in F and greater than 0F, the first four
images must reach 8. Otherwise bits 4–7 would all be zero. -/
private theorem cross (F : BinaryFamily) (a : Nat) (lo : 16 < a % 256) (last : a % 16 = 15) :
    8 ≤ act F 17 a 3 := by
  have h0 : 4 ≤ act F 17 a 0 := by
    rw [act_zero, le_signature _ _ _ (by decide)]
    omega
  apply Nat.le_of_not_gt; intro h
  have h2 := act_strict_below_cap F 17 a 2 3 (by decide) (by omega)
  have h1 := act_strict_below_cap F 17 a 1 2 (by decide) (by omega)
  have h01 := act_strict_below_cap F 17 a 0 1 (by decide) (by omega)
  have bit (i : Nat) (hi : i ≤ 3) : a % 2^(4+i+1) < 2^(4+i) := by
    rw [show 4+i = act F 17 a i by
      rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;> omega]
    exact act_residue_lt F 17 a i (Nat.lt_of_le_of_lt (act_mono F 17 a hi) (by omega))
  have := bit 0 (by decide)
  have := bit 1 (by decide)
  have := bit 2 (by decide)
  have := bit 3 (by decide)
  omega

/-- All these rows have period dividing 16. An application increases the
low byte whenever the resulting low byte is nonzero. -/
private theorem short (F : BinaryFamily) (a : Nat) (lo : 16 < a % 256)
    (hi : a % 256 < 255) (pos : a % 16 ≠ 0) : 17 ≤ act F 17 a 4 := by
  have h8 : act F 17 a 0 < 8 := act_zero_lt_of_residue F 17 a 8 (by decide) hi
  by_cases h1 : 8 ≤ act F 17 a 1
  · -- The order-eight dyadic bound puts the third image at least at 16.
    have sig : signature 17 ((F 17).mul a 3) < 8 := by
      rw [signature_mul, show signature 17 3 = 0 by decide]
      exact h8
    have ne : (F 17).mul a 3 % 2^8 ≠ 0 :=
      mt (le_signature 17 _ 8 (by decide)).mpr (Nat.not_le.mpr sig)
    have h : 16 ≤ act F 17 ((F 17).mul a 3) (act F 17 a 1) :=
      Nat.le_trans (anchors_to_bound F 17 3 (by decide) (dyadic_anchors F 3 17 (by decide)) _ ne).1
        (act_mono F 17 _ h1)
    rw [act_application, act_from_low F 17 3 1 8 3 (by decide) (v3_2 _) (by decide) (by decide)] at h
    apply Nat.le_of_not_gt; intro bad
    have := act_strict_below_cap F 17 a 3 4 (by decide) bad
    omega
  have h01 := act_strict_below_cap F 17 a 0 1 (by decide) (by omega)
  have four := act_from_low F 17 4 3 496 4 (by decide) (v4_8 _) (by decide) (by decide)
  by_cases h0 : act F 17 a 0 < 4
  · -- Cross 4 with a single application, keeping the low nibble nonzero.
    obtain ⟨e,x,ub,ge,hit,top⟩ : ∃ e x, act F 17 a (signature 17 e) < 4 ∧
        4 ≤ act F 17 a x ∧ act F 17 e x = 4 ∧ (F 17).mul a e % 256 < 255 := by
      by_cases t : act F 17 a 2 < 4
      · have s : signature 17 a < 4 :=
          Nat.lt_of_not_ge (fun g => pos ((le_signature 17 a 4 (by decide)).mp g))
        refine ⟨4,3,t,act_gt_input F 17 a 3 (by omega) (by decide),four,?_⟩
        have even : (F 17).mul a 4 % 2 = 0 := by
          apply (le_signature 17 _ 1 (by decide)).mp
          rw [signature_mul, show signature 17 4 = 2 by decide]
          exact Nat.le_trans (by decide : 1 ≤ 2) (le_act F 17 a 2 (by decide))
        omega
      · refine ⟨1,2,h0,by omega,act_from_low F 17 1 2 240 4 (by decide) (v1_4 _) (by decide) (by decide),?_⟩
        -- A low byte of 254 would already have been handled by the first case.
        rw [(F 17).mul_one]
        by_cases even : act F 17 a 0 = 0
        · have u := act_application F 17 a 1 0
          rw [even,act_zero, (F 17).mul_one, show act F 17 1 0 = 1 by rw [act_zero]; decide] at u
          have := mt (le_signature 17 ((a+1)%2^17 + 1) 8 (by decide)).mpr (by omega)
          omega
        · have := (le_signature 17 (a+1) 1 (by decide)).mp
            (by rw [← act_zero F]; omega)
          omega
    rw [← signature_mul] at ub
    have nz := mt (le_signature 17 ((F 17).mul a e) 4 (by decide)).mpr (Nat.not_le.mpr ub)
    have := grow F a e (by omega)
    have next := short F _ (by omega) top nz
    rw [← hit, ← act_application]
    exact Nat.le_trans next (act_mono F 17 _ ge)
  -- When the low nibble is F, cross 8 instead. Right application to 15
  -- then returns to index 4 and gives another strictly larger low byte.
  have h3 := cross F a lo (by
    rw [act_zero] at h0
    have := (le_signature 17 (a+1) 4 (by decide)).mp (by omega)
    omega)
  obtain ⟨e,x,lb,ub,ge,hit⟩ : ∃ e x, 5 ≤ act F 17 a (signature 17 e) ∧
      act F 17 a (signature 17 e) < 8 ∧ 8 ≤ act F 17 a x ∧ act F 17 e x = 4 := by
    by_cases h2 : 8 ≤ act F 17 a 2
    · exact ⟨2,2,show 5 ≤ act F 17 a 1 by omega, Nat.lt_of_not_ge h1, h2,
        act_from_low F 17 2 2 304 4 (by decide) (v2_4 _) (by decide) (by decide)⟩
    · exact ⟨4,3,show 5 ≤ act F 17 a 2 from Nat.le_trans (show 5 ≤ act F 17 a 1 by omega)
        (act_mono F 17 a (by decide)), Nat.lt_of_not_ge h2,h3,four⟩
  let b := (F 17).mul a e
  rw [← signature_mul] at lb ub
  have ab : a % 256 < b % 256 := grow F a e
    (mt (le_signature 17 b 8 (by decide)).mpr (Nat.not_le.mpr ub))
  have cs : congruent 17 5 ((F 17).mul b 15) 15 := congruent_lower (app_critical F 17 b 15) lb
  change (F 17).mul b 15 % 32 = 15 at cs
  have bc := grow F b 15 (by omega)
  have next := short F ((F 17).mul b 15) (by omega) (by omega) (by omega)
  have eq := application_at F 17 b 15 (fixes_below_signature F 17 b 4 lb)
    (show act F 17 15 4 = 8 from (standard_segment F 17 2 (by decide)).2.2)
  rw [eq] at next
  rw [← hit, ← act_application]
  exact Nat.le_trans next (act_mono F 17 b ge)
termination_by 256 - a % 256
decreasing_by
  · omega
  · change 256 - (F 17).mul b 15 % 256 < 256 - a % 256
    omega

/-- Each multiple of 16 through 240 begins with ordinary addition up to
the next multiple, stopping just before 256. -/
private theorem flat (F : BinaryFamily) (a s : Nat) (div : a % 16 = 0) (lo : 16 ≤ a)
    (ha : a ≤ 240) (hs : 0 < s) (lim : s ≤ 16) (hi : a + s ≤ 255) :
    (F 17).mul a s = a + s := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases h : s = 0
    · subst s
      rw [(F 17).mul_one, Nat.mod_eq_of_lt (by omega)]
    have bs := short F (a+s) (by omega) (by omega) (by omega)
    have z : (F 17).mul (a+s) 16 = 0 :=
      (le_act_iff F 17 (a+s) 4 17 (by decide)).mp bs
    rw [(F 17).row_recurrence, ih (by omega) (by omega) (by omega),
      (F 17).reduce_period z, show (a+1)%16 = 1 by omega, (F 17).mul_one, Nat.mod_eq_of_lt (by omega)]
    omega

/-- The two products 15 * 15 and 240 * 15 link the desired action to
the standard dyadic segment from 8 to 16. -/
theorem thirteen (F : BinaryFamily) :
    (F 17).mul 13 4 = 65536 := by
  have seq (r : Nat) (hr : r ≤ 15) : (F 17).mul 15 r = 16 * r := by
    induction r with
    | zero => rw [(F 17).mul_zero, Nat.mul_zero]
    | succ r ih =>
      by_cases h : r = 0
      · subst r
        rw [(F 17).mul_one]
      rw [(F 17).row_recurrence, ih (by omega), Nat.mul_succ]
      exact flat F (16*r) 16 (Nat.mul_mod_right _ _) (by omega) (by omega)
        (by decide) (by decide) (by omega)
  have p : (F 17).mul 15 15 = 240 := seq 15 (by decide)
  have q : (F 17).mul 240 15 = 255 := flat F 240 15 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have p0 : act F 17 15 0 = 4 := (standard_segment F 17 2 (by decide)).2.1
  have p4 : act F 17 15 4 = 8 := (standard_segment F 17 2 (by decide)).2.2
  have q4 := application_at F 17 15 15 p0 p0
  rw [p, p4] at q4
  have j1 := act_from_low F 17 1 1 12 2 (by decide) (v1_2 (F 9)) (by decide) (by decide)
  have j2 := act_from_low F 17 1 2 240 4 (by decide) (v1_4 (F 9)) (by decide) (by decide)
  have a1 := act_from_low F 17 13 1 496 4 (by decide) (v13_2 (F 9)) (by decide) (by decide)
  have e13 : (F 17).mul 13 1 = 14 := by rw [(F 17).mul_one]
  have e14 : (F 17).mul 14 1 = 15 := by rw [(F 17).mul_one]
  have b1 : act F 17 14 1 = 4 := by
    have h := act_application F 17 14 1 0
    rw [e14, show act F 17 14 0 = 0 by rw [act_zero]; decide,
        show act F 17 1 0 = 1 by rw [act_zero]; decide] at h
    exact h.symm.trans p0
  have b2 := application_at F 17 14 1 b1 j1
  rw [e14, p4] at b2
  have last : act F 17 13 2 = 16 := calc
    act F 17 13 2 = act F 17 14 4 := by rw [← application_at F 17 13 1 a1 j1, e13]
    _ = act F 17 15 8 := by rw [← application_at F 17 14 1 b2.symm j2, e14]
    _ = act F 17 240 8 := by rw [← application_at F 17 15 15 p4 p4, p]
    _ = act F 17 255 8 := by rw [← application_at F 17 240 15 q4 p4, q]
    _ = 16 := (standard_segment F 17 3 (by decide)).2.2
  exact (Nat.mod_eq_of_lt ((F 17).mul_lt 13 4)).symm.trans
    (residue_at_signature (by decide : 16 < 17) last)

end Q5Bounds.FiniteTable.Thirteen

/-! ## The first crossings

The comparisons follow hzy's arguments in two-superhuge/lean
(Two/LowCap, Two/SmallGate, Two/SmallLiteral and CertEndpoints).
All the thresholds are read in a single table attaining period 32.
-/

namespace Q5Bounds.Q5
open FiniteTable Lower

/-- The first nonzero entry in a column occurs one order past the
last zero. The test can use a different row representative at each order. -/
private theorem firstHit {m v : Nat} {P : Nat → Prop}
    (live : v < m) (test : ∀ d ≤ m, d ≤ v ↔ ¬ P d) :
    IsLeast {d | P d} (v+1) := by
  constructor
  · exact Classical.byContradiction fun h => (Nat.not_succ_le_self v) ((test _ live).mpr h)
  · intro d hd
    exact Nat.le_of_not_gt fun bad => (test d (by omega)).mp (by omega) hd

private theorem firstColumn {F : BinaryFamily} {m a k : Nat} (h : act F m a k < m) :
    IsLeast {d | (F d).mul a (2^k) ≠ 0} (act F m a k + 1) :=
  firstHit h fun d hd => by rw [le_act_iff F m a k d hd, not_not]

private theorem pin13 {F : BinaryFamily} {m : Nat} (h : act F m 13 2 < m) :
    act F m 13 2 = 16 := by
  have base : act F 17 13 2 = 16 := by
    change signature 17 ((F 17).mul 13 4) = 16
    rw [Thirteen.thirteen]
    decide
  have e := (firstColumn h).unique (firstColumn (show act F 17 13 2 < 17 by omega))
  exact (Nat.succ.inj e).trans base

section
variable (F : BinaryFamily) (m : Nat)
local notation "J" => act F m

/-- The word sends 7[2] to 13[16], so its image of 6 is strictly smaller.
For the other direction, transport the congruence 11 ≡ 1 ∘ 1 by row 12. -/
theorem thresholdActions (hm : PeriodAtLeast32 (F m)) :
    J (thresholdRow (F m)) 6 < J 13 16 ∧ J 13 16 < J 11 4 ∧
    J 11 4 < J 1 4 ∧ J 1 4 < m := by
  have d := higherData F m hm
  have l := liftRows hm
  have h9 := l.large
  have upper := d.five_lt_six.trans (d.six_lt_seven.trans (d.seven_lt_eight.trans d.eight_lt_upper))
  have live := upper.trans d.upper_below
  have a2 := act_from_low F m 12 2 464 4 h9 (LowProducts.v12_4 (F 9)) (by decide) (by decide)
  have am : J 12 (J 7 2) = J 11 4 := by
    simpa only [d.k2,l.j2] using next_small F m 11 2 h9 (by decide)
  have pin := pin13 (show J 13 2 < m from (act_mono F m 13 (by decide : 2 ≤ 4)).trans_lt
    (l.a134.trans_lt (d.mu_lt_five.trans live)))
  have middle : J 13 16 < J 11 4 := by
    let C := (F m).mul 12 11
    have value : J C 4 = J 11 4 := (application_at F m 12 11 a2 d.k2).trans am
    have small : J C 2 < J 11 4 := (act_strict_below_cap F m C 2 4 (by decide)
      (value.trans_lt live)).trans_eq value
    have lift := congruent_transport F m d.square 12
    rw [am, (F m).mul_comp] at lift
    have eq := congruent_read F m lift small
    have step : (F m).mul 12 1 = 13 := mul_next_small F m 12 h9 (by decide)
    rw [step, act_composition, pin] at eq
    exact eq.symm.trans_lt small
  refine ⟨?_,middle,upper,d.upper_below⟩
  have hit : J (thresholdRow (F m)) (J 7 2) = J 13 16 := by
    have h := (Two.Small.entrance F m hm).2.2.2
    rw [pin] at h
    exact h
  exact (act_strict_below_cap F m _ 6 _ (by have := d.mu_lower; omega)
    (hit.trans_lt (middle.trans live))).trans_eq hit

end

theorem firstWord {m k : Nat} (live : act tables m (thresholdRow (tables m)) k < m) :
    IsLeast {d | (tables d).mul (thresholdRow (tables d)) (2^k) ≠ 0}
      (act tables m (thresholdRow (tables m)) k + 1) := by
  apply firstHit live
  intro d h
  have p := (tables m).projection (tables d) (Nat.pow_dvd_pow 2 h)
  have step (a b z : Nat) :
      (tables d).mul ((tables m).mul a b) z = (tables d).mul ((tables d).mul a b) z := by
    rw [← (tables d).mul_mod_left ((tables m).mul a b) z,p]
  rw [le_act_iff tables m _ _ d h, not_not]
  unfold thresholdRow
  rw [step,step,step]

private theorem periodTest (a k d : Nat) :
    (tables d).mul a (2^k) ≠ 0 ↔ 2^(k+1) ≤ period d a := by
  obtain ⟨m,_,eq⟩ := period_is_power_two tables d a _ (period_spec d a)
  constructor
  · intro w
    have high : k < m := lt_of_not_ge (fun t => w
      (((tables d).firstZero_iff_mod (period_spec d a) _).mpr
        (Nat.mod_eq_zero_of_dvd (eq.symm ▸ Nat.pow_dvd_pow 2 t))))
    rw [eq]
    exact Nat.pow_le_pow_right (by decide) high
  · intro h z
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k)).not_ge
      (h.trans ((tables d).firstZero_le_of_zero (period_spec d a) (Nat.one_le_pow _ _ (by decide)) z))

private theorem firstPeriod {m a k : Nat} (h : act tables m a k < m) :
    IsLeast {d | 2^(k+1) ≤ period d a} (act tables m a k + 1) ∧
    period (act tables m a k + 1) a = 2^(k+1) := by
  let v := act tables m a k
  have first : IsLeast {d | 2^(k+1) ≤ period d a} (v+1) := by
    simp_rw [← periodTest]
    exact firstColumn h
  refine ⟨first, Nat.le_antisymm ?_ first.1⟩
  have prev : period v a ≤ 2^k := (tables v).firstZero_le_of_zero (period_spec v a)
    (Nat.two_pow_pos k) ((le_act_iff tables m a k v h.le).mp le_rfl)
  change period (v+1) a ≤ 2^(k+1)
  rw [Nat.pow_succ]
  rcases period_stays_or_doubles (tables (v+1)) (tables v)
    (period_spec (v+1) a) (period_spec v a) with same | dbl <;> omega

/-- If q(5) exists, all four earlier thresholds exist and are strictly
ordered. The first two use literal table entries and the next two use
periods, in each case at the least possible table order. -/
theorem q13_threshold_chain (h : ∃ d, 32 ≤ period d 1) :
    ∃ d4 d64 q13 q11 : Nat,
      IsLeast {d | (tables d).mul (thresholdRow (tables d)) 4 ≠ 0} d4 ∧
      IsLeast {d | (tables d).mul (thresholdRow (tables d)) 64 ≠ 0} d64 ∧
      IsLeast {d | 2^17 ≤ period d 13} q13 ∧
      IsLeast {d | 32 ≤ period d 11} q11 ∧
      period q13 13 = 2^17 ∧ period q11 11 = 32 ∧
      d4 < d64 - 1 ∧ d64 - 1 < d64 ∧ d64 < q13 ∧ q13 < q11 ∧ q11 < q5 h := by
  have hm := firstTable h
  obtain ⟨a,b,c,e⟩ := thresholdActions tables (q5 h) hm
  have h11 := c.trans e
  have h13 := b.trans h11
  have h64 := a.trans h13
  have h46 := act_strict_below_cap tables (q5 h) _ 4 6 (by decide) h64
  have h24 := act_strict_below_cap tables (q5 h) _ 2 4 (by decide) (h46.trans h64)
  obtain ⟨first13,eq13⟩ := firstPeriod h13
  obtain ⟨first11,eq11⟩ := firstPeriod h11
  exact ⟨_,_,_,_, firstWord (h24.trans (h46.trans h64)), firstWord h64,
    first13, first11, eq13, eq11, by omega, by omega, by omega, by omega, by omega⟩

end Q5Bounds.Q5
