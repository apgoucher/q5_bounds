-- Adapted from hzyhhzy/laver-table-results, LaverLowerBounds/{FinitePeriods,
-- LowConstants,ShortInitialization,HigherConstants,CappedAlgebra,FirstFanInsertion}.lean.
import Q5Bounds.Q5.Lower.AtlasBase
import Q5Bounds.Q5.Lower.AtlasProducts

/-!
# The finite entrance to the period-32 bound

The strict inequalities below use only unsaturated values of the actions.
In particular, the first endpoint inequality is proved before comparing
the remaining points with it.
-/

namespace Q5Bounds.FiniteTable

abbrev PeriodAtLeast32 {size : Nat} (T : FiniteTable size) := T.Meets 5

theorem periodAtLeast32_iff (family : BinaryFamily) (m : Nat) :
    PeriodAtLeast32 (family m) ↔ (family m).mul 1 16 ≠ 0 := by
  constructor
  · intro h hz
    obtain ⟨p, hp⟩ := (family m).exists_firstZero 1
    have hlarge := h p hp
    exact hp.2.2 16 (by decide) (by omega) hz
  · intro h p hp
    obtain ⟨k, _, hk⟩ := period_is_power_two family m 1 p hp
    by_cases hlarge : 5 ≤ k
    · have hpow := Nat.pow_le_pow_right (n := 2) (by decide) hlarge
      simpa only [← hk] using hpow
    · have hkle : k ≤ 4 := by omega
      have hpowdiv : 2 ^ k ∣ 2 ^ 4 := Nat.pow_dvd_pow 2 hkle
      have hmod : 16 % p = 0 := by
        rw [hk]
        exact Nat.mod_eq_zero_of_dvd hpowdiv
      have hz := ((family m).firstZero_iff_mod hp 16).mpr hmod
      exact False.elim (h hz)

theorem signature_mod_eq {m a b : Nat} (h : a % 2 ^ m = b % 2 ^ m) :
    signature m a = signature m b := by
  apply signature_ext
  intro r hr
  rw [residue_agree_lower h hr]

open LowProducts

theorem signature_lift {r m a : Nat} (hr : r ≤ m) (hs : signature r a < r) :
    signature m a = signature r a := by
  let s := signature r a
  have hsr : s ≤ r := signature_le r a
  have hsm : s ≤ m := Nat.le_trans hsr hr
  have hz : a % 2 ^ s = 0 := (le_signature r a s hsr).mp (Nat.le_refl _)
  have hlo : s ≤ signature m a := (le_signature m a s hsm).mpr hz
  have hnot : ¬ s + 1 ≤ signature m a := by
    intro h
    have hsr' : s + 1 ≤ r := by omega
    have hz' := (le_signature m a (s + 1) (Nat.le_trans hsr' hr)).mp h
    have hbad := (le_signature r a (s + 1) hsr').mpr hz'
    omega
  omega

theorem act_from_low (family : BinaryFamily) (m a x v y : Nat) (hm : 9 ≤ m)
    (hvalue : (family 9).mul a (2 ^ x) = v)
    (hsig : signature 9 v = y) (hy : y < 9) : act family m a x = y := by
  have hv : v < 2 ^ 9 := hvalue ▸ (family 9).mul_lt a (2 ^ x)
  have hproj : (family m).mul a (2 ^ x) % 2 ^ 9 = v % 2 ^ 9 := by
    rw [(family m).projection (family 9) (Nat.pow_dvd_pow 2 hm), hvalue,
      Nat.mod_eq_of_lt hv]
  have hs9 : signature 9 ((family m).mul a (2 ^ x)) = y :=
    (signature_mod_eq hproj).trans hsig
  have hlift := signature_lift hm (show signature 9 ((family m).mul a (2 ^ x)) < 9 by omega)
  exact hlift.trans hs9

theorem threshold_gt_nine (family : BinaryFamily) (m : Nat)
    (hm : PeriodAtLeast32 (family m)) : 9 < m := by
  have hnonzero := (periodAtLeast32_iff family m).mp hm
  by_cases h : 9 < m
  · exact h
  · have hle : m ≤ 9 := by omega
    have hproj := (family 9).projection (family m) (Nat.pow_dvd_pow 2 hle) 1 16
    rw [v1_16 (family 9), Nat.zero_mod] at hproj
    exact False.elim (hnonzero hproj.symm)

theorem threshold_unsaturated (family : BinaryFamily) (m : Nat)
    (hm : PeriodAtLeast32 (family m)) : act family m 1 4 < m := by
  have hz := (periodAtLeast32_iff family m).mp hm
  have hle := act_le family m 1 4
  have hnot : ¬ m ≤ act family m 1 4 := by
    intro h
    have hbad := (le_act_iff family m 1 4 m (Nat.le_refl _)).mp h
    exact hz hbad
  omega

theorem low_square (family : BinaryFamily) (m : Nat) (hm : 9 ≤ m) :
    congruent m 3 3 ((family m).comp 1 1) := by
  let c := (family m).comp 1 1
  have hproj := (family m).projection (family 9) (Nat.pow_dvd_pow 2 hm) c 1
  have hprod : (family 9).mul c 1 = 12 := by
    rw [← hproj]
    change (family m).mul ((family m).comp 1 1) 1 % 2 ^ 9 = 12
    rw [(family m).comp_one, (family m).projection (family 9) (Nat.pow_dvd_pow 2 hm)]
    exact v1_2 (family 9)
  rw [(family 9).mul_one] at hprod
  have hpred := (family 9).predecessor_successor c
  rw [hprod] at hpred
  have hc : c % 512 = 11 := hpred.symm
  have hc' : c % 8 = 3 := by
    have he := residue_agree_lower (show c % 2 ^ 9 = 11 % 2 ^ 9 from hc) (by decide : 3 ≤ 9)
    exact he
  unfold congruent
  rw [Nat.min_eq_left (by omega : 3 ≤ m)]
  exact hc'.symm

theorem low_mu (family : BinaryFamily) (m : Nat) (hm : 9 ≤ m) :
    9 ≤ act family m 7 2 := by
  apply (le_act_iff family m 7 2 9 hm).mpr
  exact v7_4 (family 9)

theorem signature_from_nine (m a y : Nat) (hm : 9 ≤ m)
    (h : signature 9 a = y) (hy : y < 9) : signature m a = y := by
  exact (signature_lift hm (show signature 9 a < 9 by omega)).trans h

theorem next_small (family : BinaryFamily) (m n x : Nat) (hm : 9 ≤ m) (hn : n < 12) :
    act family m (n + 1) (act family m n x) =
      act family m n (act family m 1 x) := by
  have hpow : 512 ≤ 2 ^ m := Nat.pow_le_pow_right (n := 2) (by decide) hm
  have he : (family m).mul n 1 = n + 1 := by
    rw [(family m).mul_one, Nat.mod_eq_of_lt (by omega : n + 1 < 2 ^ m)]
  rw [← he]
  exact act_application family m n 1 x

/-- Concrete finite-table version of the guarded double-action lemma. -/
theorem guarded_double (family : BinaryFamily) (m e β : Nat)
    (hsquare : congruent m 3 3 ((family m).comp 1 1))
    (hsmall : act family m 3 1 = 3) (he : act family m e 3 < m)
    (hβ : β < act family m e 1) :
    act family m ((family m).mul e 1) (act family m ((family m).mul e 1) β) <
      act family m e 3 :=
by
  have ht := congruent_transport family m hsquare e
  rw [(family m).mul_comp] at ht
  have hend : act family m ((family m).mul e 3) (act family m e 1) = act family m e 3 := by
    rw [act_application, hsmall]
  have hlt : act family m ((family m).mul e 3) β < act family m e 3 := by
    have hh := act_strict_below_cap family m ((family m).mul e 3) β (act family m e 1) hβ
      (by simpa only [hend] using he)
    simpa only [hend] using hh
  have hread := congruent_read family m ht hlt
  rw [act_composition] at hread
  exact hread ▸ hlt

theorem mul_next_small (family : BinaryFamily) (m n : Nat) (hm : 9 ≤ m) (hn : n < 12) :
    (family m).mul n 1 = n + 1 := by
  have hpow : 512 ≤ 2 ^ m := Nat.pow_le_pow_right (n := 2) (by decide) hm
  rw [(family m).mul_one, Nat.mod_eq_of_lt (by omega)]

/-- The finite high-point data needed for the explicit fan and feedback terms.
Every field is proved below from the ordinary finite table and threshold 32. -/
structure HigherData (family : BinaryFamily) (m : Nat) : Prop where
  square : congruent m (act family m 7 2) 11 ((family m).comp 1 1)
  mu_lower : 9 ≤ act family m 7 2
  p84 : act family m 8 4 = act family m 7 2
  k0 : act family m 11 0 = 2
  k1 : act family m 11 1 = 4
  k2 : act family m 11 2 = act family m 7 2
  k_mu : act family m 11 (act family m 7 2) = act family m 10 4
  mu_lt_five : act family m 7 2 < act family m 11 4
  five_lt_six : act family m 11 4 < act family m 10 4
  six_lt_seven : act family m 10 4 < act family m 11 (act family m 11 4)
  seven_lt_eight : act family m 11 (act family m 11 4) < act family m 9 4
  eight_lt_upper : act family m 9 4 < act family m 1 4
  upper_below : act family m 1 4 < m

theorem higherData (family : BinaryFamily) (m : Nat) (hm : PeriodAtLeast32 (family m)) :
    HigherData family m := by
  have h9 : 9 ≤ m := Nat.le_of_lt (threshold_gt_nine family m hm)
  have next := mul_next_small family m
  have n1 := next 1 h9 (by decide)
  have n2 := next 2 h9 (by decide)
  have n3 := next 3 h9 (by decide)
  have n4 := next 4 h9 (by decide)
  have n5 := next 5 h9 (by decide)
  have n6 := next 6 h9 (by decide)
  have n7 := next 7 h9 (by decide)
  have n8 := next 8 h9 (by decide)
  have n9 := next 9 h9 (by decide)
  have n10 := next 10 h9 (by decide)
  have p11 := act_from_low family m 1 1 12 2 h9 (LowProducts.v1_2 (family 9)) (by decide) (by decide)
  have p12 := act_from_low family m 1 2 240 4 h9 (LowProducts.v1_4 (family 9)) (by decide) (by decide)
  have p22 := act_from_low family m 2 2 304 4 h9 (LowProducts.v2_4 (family 9)) (by decide) (by decide)
  have p31 := act_from_low family m 3 1 8 3 h9 (LowProducts.v3_2 (family 9)) (by decide) (by decide)
  have p32 := act_from_low family m 3 2 464 4 h9 (LowProducts.v3_4 (family 9)) (by decide) (by decide)
  have p42 := act_from_low family m 4 2 8 3 h9 (LowProducts.v4_4 (family 9)) (by decide) (by decide)
  have p51 := act_from_low family m 5 1 504 3 h9 (LowProducts.v5_2 (family 9)) (by decide) (by decide)
  have p61 := act_from_low family m 6 1 504 3 h9 (LowProducts.v6_2 (family 9)) (by decide) (by decide)
  have p71 := act_from_low family m 7 1 496 4 h9 (LowProducts.v7_2 (family 9)) (by decide) (by decide)
  have p82 := act_from_low family m 8 2 12 2 h9 (LowProducts.v8_4 (family 9)) (by decide) (by decide)
  have p91 := act_from_low family m 9 1 508 2 h9 (LowProducts.v9_2 (family 9)) (by decide) (by decide)
  have p101 := act_from_low family m 10 1 508 2 h9 (LowProducts.v10_2 (family 9)) (by decide) (by decide)
  have k0 := act_from_low family m 11 0 12 2 h9 (LowProducts.v11_1 (family 9)) (by decide) (by decide)
  have k1 := act_from_low family m 11 1 496 4 h9 (LowProducts.v11_2 (family 9)) (by decide) (by decide)
  have sig2 : signature m 2 = 1 := signature_from_nine m 2 1 h9 (by decide) (by decide)
  have sig4 : signature m 4 = 2 := signature_from_nine m 4 2 h9 (by decide) (by decide)
  have sig8 : signature m 8 = 3 := signature_from_nine m 8 3 h9 (by decide) (by decide)
  let mu := act family m 7 2
  have hmu : 9 ≤ mu := low_mu family m h9
  have hs : act family m 1 4 < m := threshold_unsaturated family m hm
  have p24 : act family m 2 4 = act family m 1 4 := by
    simpa only [p12] using next_small family m 1 2 h9 (by decide)
  have p34 : act family m 3 4 = act family m 1 4 := by
    simpa only [p22, p12, p24] using next_small family m 2 2 h9 (by decide)
  have p44 : act family m 4 4 = act family m 1 4 := by
    simpa only [p32, p12, p34] using next_small family m 3 2 h9 (by decide)
  have p53 : act family m 5 3 = act family m 1 4 := by
    simpa only [p42, p12, p44] using next_small family m 4 2 h9 (by decide)
  have p63 : act family m 6 3 = act family m 5 2 := by
    simpa only [p51, p11] using next_small family m 5 1 h9 (by decide)
  have h52 : act family m 5 2 < act family m 1 4 := by
    have he := act_strict_below_cap family m 5 2 3 (by decide) (by omega)
    omega
  have h77 : act family m 7 mu < act family m 5 2 := by
    have he := guarded_double family m 6 2 (low_square family m h9) p31 (by omega)
      (by rw [p61]; decide)
    rw [n6, p63] at he
    exact he
  have h94 : act family m 9 4 < act family m 1 4 := by
    have p13 := act_from_low family m 1 3 256 8 h9 (LowProducts.v1_8 (family 9)) (by decide) (by decide)
    have p83 := act_from_low family m 8 3 496 4 h9 (LowProducts.v8_8 (family 9)) (by decide) (by decide)
    have h74 := act_strict_below_cap family m 7 4 mu (by omega) (by omega)
    have h8mu : act family m 8 mu = act family m 7 4 := by
      simpa only [p12] using next_small family m 7 2 h9 (by decide)
    have p94 : act family m 9 4 = act family m 8 8 := by
      simpa only [p83, p13] using next_small family m 8 3 h9 (by decide)
    have h88 := act_strict_below_cap family m 8 8 mu (by omega) (by omega)
    omega
  have hmu_cap : mu ≤ m := act_le family m 7 2
  have hmu52 : mu ≤ act family m 5 2 := by
    have he := le_act family m 7 mu hmu_cap
    omega
  have p62 : act family m 6 2 = act family m 7 3 := by
    symm
    simpa only [p61, p11] using next_small family m 6 1 h9 (by decide)
  have hmu62 : mu ≤ act family m 6 2 := by
    rw [p62]
    exact act_mono family m 7 (by decide : 2 ≤ 3)
  have p84 : act family m 8 4 = mu := by
    simpa only [p71, p11] using next_small family m 7 1 h9 (by decide)
  have p92 : act family m 9 2 = mu := by
    simpa only [p82, p12, p84] using next_small family m 8 2 h9 (by decide)
  have p102 : act family m 10 2 = mu := by
    simpa only [p91, p11, p92] using next_small family m 9 1 h9 (by decide)
  have k2 : act family m 11 2 = mu := by
    simpa only [p101, p11, p102] using next_small family m 10 1 h9 (by decide)
  have p10mu : act family m 10 mu = act family m 9 4 := by
    simpa only [p92, p12] using next_small family m 9 2 h9 (by decide)
  have kmu : act family m 11 mu = act family m 10 4 := by
    simpa only [p102, p12] using next_small family m 10 2 h9 (by decide)
  have p124 : act family m 12 4 = mu := by
    simpa only [k1, p11, k2] using next_small family m 11 1 h9 (by decide)
  have p12mu : act family m 12 mu = act family m 11 4 := by
    simpa only [k2, p12] using next_small family m 11 2 h9 (by decide)
  have h104 : act family m 10 4 < act family m 9 4 := by
    have he := act_strict_below_cap family m 10 4 mu (by omega) (by omega)
    omega
  have hk4 : act family m 11 4 < act family m 10 4 := by
    have he := act_strict_below_cap family m 11 4 mu (by omega) (by omega)
    omega
  have hmu_k4 : mu < act family m 11 4 := by
    have he := act_strict_below_cap family m 12 4 mu (by omega) (by omega)
    omega
  have c10 : congruent m mu 10 ((family m).mul 8 2) := by
    have he := flatten_step family m (r := mu) (a := 8) (word := 9) (tail := 1) (c := 1)
      (by rw [n8]; rfl) (by rw [sig8]; have := act_mono family m 9 (show 2 ≤ 3 by decide); omega)
    simpa only [n9, n1] using he
  have c11 : congruent m mu 11 ((family m).mul 8 3) := by
    have he := flatten_step family m (c := 1) c10
      (by rw [sig8]; have := act_mono family m 10 (show 2 ≤ 3 by decide); omega)
    simpa only [n10, n2] using he
  have c6 : congruent m mu 6 ((family m).mul 4 2) := by
    have he := flatten_step family m (r := mu) (a := 4) (word := 5) (tail := 1) (c := 1)
      (by rw [n4]; rfl) (by simpa only [sig4] using hmu52)
    simpa only [n5, n1] using he
  have c7 : congruent m mu 7 ((family m).mul 4 3) := by
    have he := flatten_step family m (c := 1) c6 (by simpa only [sig4] using hmu62)
    simpa only [n6, n2] using he
  have c8 : congruent m mu 8 ((family m).mul 4 4) := by
    have he := flatten_step family m (c := 1) c7 (by rw [sig4]; exact Nat.le_refl _)
    simpa only [n7, n3] using he
  have ueq : (family m).mul 4 4 = (family m).mul 3 2 := by
    have he := (family m).mul_distrib 3 1 1
    rw [n1, n3] at he
    exact he.symm
  rw [ueq] at c8
  let U := (family m).mul 3 2
  let V := (family m).mul U 3
  have cv : congruent m mu 11 V :=
    congruent_trans c11 (congruent_mul family m c8 (congruent_refl m mu 3))
  have sigU : signature m U = 3 := by dsimp [U]; rw [signature_mul, sig2, p31]
  have u2 : act family m U 2 = 2 := fixes_below_signature family m U 2 (by rw [sigU]; decide)
  have u4 : act family m U 4 = act family m 1 4 := by
    have he := act_application family m 3 2 2
    simpa only [p32, p22, p34] using he
  have v2 : act family m V 2 = act family m 1 4 := by
    have he := act_application family m U 3 2
    simpa only [u2, p32, u4] using he
  have hvcut : mu ≤ act family m V (signature m U) := by
    rw [sigU]
    have he := act_mono family m V (show 2 ≤ 3 by decide)
    omega
  have cc := congruent_lower (app_comp_congruent family m U 3) hvcut
  have e1 : (family m).comp U 3 = (family m).comp 3 2 := ((family m).comp_swap 3 2).symm
  have e2 : (family m).comp 3 2 = (family m).comp 2 1 := by
    simpa only [n2] using ((family m).comp_swap 2 1).symm
  have e3 : (family m).comp 2 1 = (family m).comp 1 1 := by
    simpa only [n1] using ((family m).comp_swap 1 1).symm
  rw [e1, e2, e3] at cc
  have ksquare : congruent m mu 11 ((family m).comp 1 1) := congruent_trans cv cc
  let Q := (family m).mul 10 11
  have cq := congruent_transport family m ksquare 10
  rw [(family m).mul_comp, n10, p10mu] at cq
  have qmu : act family m Q mu = act family m 9 4 := by
    have he := act_application family m 10 11 2
    simpa only [p102, k2, p10mu] using he
  have q2 : act family m Q 2 = act family m 10 4 := by
    have he := act_application family m 10 11 1
    simpa only [p101, k1] using he
  have q4lt : act family m Q 4 < act family m 9 4 := by
    have he := act_strict_below_cap family m Q 4 mu (by omega) (by omega)
    omega
  have q2lt : act family m 10 4 < act family m Q 4 := by
    have he := act_strict_below_cap family m Q 2 4 (by decide) (by omega)
    omega
  have q4eq : act family m Q 4 = act family m 11 (act family m 11 4) := by
    have he := congruent_read family m cq q4lt
    rw [act_composition] at he
    exact he
  exact ⟨ksquare, hmu, p84, k0, k1, k2, kmu, hmu_k4, hk4, by omega, by omega, h94, hs⟩

theorem ten_low (family : BinaryFamily) (m : Nat) (hm : PeriodAtLeast32 (family m)) :
    signature m 10 = 1 ∧ act family m 10 1 = 2 ∧ act family m 10 2 = act family m 7 2 := by
  have h9 : 9 ≤ m := Nat.le_of_lt (threshold_gt_nine family m hm)
  have p11 := act_from_low family m 1 1 12 2 h9 (LowProducts.v1_2 (family 9)) (by decide) (by decide)
  have p101 := act_from_low family m 10 1 508 2 h9 (LowProducts.v10_2 (family 9)) (by decide) (by decide)
  have hd := higherData family m hm
  have he := next_small family m 10 1 h9 (by decide)
  rw [p101, p11, hd.k2] at he
  exact ⟨signature_from_nine m 10 1 h9 (by decide) (by decide), p101, he.symm⟩

end Q5Bounds.FiniteTable
