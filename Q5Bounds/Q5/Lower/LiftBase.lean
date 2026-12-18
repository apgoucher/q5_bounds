import Q5Bounds.Q5.Lower.AtlasBase
import Q5Bounds.Q5.Lower.GridBase

/-!
# A single lift of a four-point grid

We use two congruences. The first one allows the lift to have the required
upper endpoint without changing its low rows. The second gives an actor
critical at the new bottom which agrees with the graph throughout those rows.
-/

namespace Q5Bounds.Q5.Lower
open FiniteTable

def LiftPrecision (A : BinaryFamily) (m : Nat) : Prop :=
  ∃ X ℓ, congruent m (act A m 9 3) X ((A m).comp 11 11) ∧
    act A m X (act A m 7 2) = act A m 9 3 ∧
    congruent m ℓ ((A m).mul 8 3) 11 ∧ act A m 11 5 < ℓ ∧ ℓ ≤ act A m 9 3

def LiftData (A : BinaryFamily) (m n s : Nat) : Prop :=
  ∃ (z : Nat → Nat) (J G w q r : Nat), Grid A m n z ∧ signature m J = 0 ∧
    act A m J 0 = q ∧ act A m J w = r ∧ 0 < w ∧ w < q ∧ q < r ∧
    r < act A m J q ∧ act A m J q < act A m J r ∧ act A m J r = z 0 ∧
    signature m G = z 0 ∧ ∀ i, i < s →
      act A m J (z i) = act A m G (z i) ∧ act A m G (z i) < z s

/-- Small table entries used to calculate the two actors. -/
structure LiftRows (A : BinaryFamily) (m : Nat) : Prop where
  large : 9 ≤ m
  j0 : act A m 1 0 = 1
  j1 : act A m 1 1 = 2
  j2 : act A m 1 2 = 4
  a30 : act A m 3 0 = 2
  a31 : act A m 3 1 = 3
  a32 : act A m 3 2 = 4
  a83 : act A m 8 3 = 4
  k0 : act A m 11 0 = 2
  k1 : act A m 11 1 = 4
  k2 : act A m 11 2 = act A m 7 2
  a130 : act A m 13 0 = 1
  a132 : 5 < act A m 13 2
  a134 : act A m 13 4 = act A m 7 2
  a151 : act A m 15 1 = 5
  lower : 9 ≤ act A m 7 2
  mu_lt : act A m 7 2 < act A m 11 4

namespace LiftRows

variable {A : BinaryFamily} {m H X ℓ : Nat}

local notation "f" => act A m
local notation "σ" => signature m

/-- Applying a fixed actor to congruent right factors of a composition
raises precision to the image of the old precision. -/
theorem compTransport (A : BinaryFamily) (m : Nat) {a b r : Nat}
    (h : congruent m r a b) (e : Nat) :
    congruent m (act A m e r) ((A m).comp e a) ((A m).comp e b) := by
  have hs : congruent m r (a+1) (b+1) := Nat.add_mod_eq_add_mod_right 1 h
  have ht := congruent_transport A m hs e
  rw [← (A m).comp_one e a, ← (A m).comp_one e b, (A m).mul_one, (A m).mul_one] at ht
  unfold congruent at *
  have hd := Nat.pow_dvd_pow 2 (Nat.min_le_right (act A m e r) m)
  rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_mod_of_dvd _ hd] at ht
  exact mod_succ_injective (Nat.two_pow_pos _) ht

private theorem residueZero {a r : Nat} (ha : f a 0 = r) (hr : r < m) :
    congruent m (r+1) a (2^r-1) := by
  change σ ((A m).mul a 1) = r at ha
  rw [(A m).mul_one] at ha
  have hh := residue_at_signature hr ha
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hr)] at hh
  unfold congruent
  rw [Nat.min_eq_left hr]
  apply mod_succ_injective (Nat.two_pow_pos _)
  rw [hh, Nat.sub_add_cancel (Nat.two_pow_pos r),
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_succ (by decide : 1 < 2))]

private theorem odd {a : Nat} (h : 1 ≤ m) (ha : a % 2 = 1) : σ a = 0 := by
  by_cases ne : σ a = 0
  · exact ne
  have hz := (le_signature m a 1 h).mp (by omega)
  change a % 2 = 0 at hz
  omega

/-- The predecessor of 13 * 3 has the right residue to agree at low
levels with row 1, but sends index 2 to μ. -/
theorem predecessor (R : LiftRows A m) :
    ∃ L, congruent m 2 L 1 ∧ 5 < f L 1 ∧ f L 2 = f 7 2 := by
  have h := R.large
  let d := (A m).mul 13 3
  have hd : σ d = 1 := by
    dsimp [d]
    rw [signature_mul, odd (by omega) (by decide : 3 % 2 = 1), R.a130]
  have nd : d ≠ 0 := by
    intro e
    rw [e, signature_zero] at hd
    omega
  let L := d-1
  have hL : (A m).mul L 1 = d := by
    rw [(A m).mul_one, show L+1=d by unfold L; omega, Nat.mod_eq_of_lt ((A m).mul_lt ..)]
  have l0 : f L 0 = 1 := by change σ ((A m).mul L 1) = 1; rw [hL, hd]
  have l1 : f L 1 = f 13 2 := by
    have t := act_application A m L 1 0
    rw [l0, hL, R.j0] at t
    exact t.symm.trans (application_at A m 13 3 R.a130 R.a30)
  have l2 := act_application A m L 1 1
  rw [R.j1, hL, l1, show d = (A m).mul 13 3 from rfl, act_application, R.a32, R.a134] at l2
  exact ⟨L, residueZero l0 (by omega), by rw [l1]; exact R.a132, l2.symm⟩

/-- The low part of the graph has an actor critical at the new bottom.
The precision condition is used twice, first at P(x) and then at V(P(x)). -/
theorem agreement (R : LiftRows A m) (h0 : f H 0 = 0) (hlive : f H (f 9 3) < m)
    (htop : f ((A m).mul H 11) (f ((A m).mul H 11) (f H 5)) < m)
    (hd : congruent m ℓ ((A m).mul 8 3) 11) (hℓ : f 11 5 < ℓ) (hv : ℓ ≤ f 9 3) :
    let P := (A m).mul H 1
    let V := (A m).mul H 11
    ∃ G, σ G = f H (f 11 4) ∧ ∀ x, x < f H 1 →
      let z := f V (f V (f P x))
      f V z = f G z ∧ f V z < f V (f V (f H 5)) := by
  intro P V
  let T := (A m).mul H 2
  let W := (A m).mul H 3
  let U := (A m).mul H 8
  let E₁ := (A m).comp ((A m).mul W P) T
  let E := (A m).mul U ((A m).mul W E₁)
  let D := (A m).mul U W
  have large := R.large
  have h5 := le_act A m 11 5 (by omega)
  have cap {a} (ha : a ≤ f 9 3) : f H a < m :=
    Nat.lt_of_le_of_lt (act_mono A m H ha) hlive
  have hc : f H 5 < m := cap (by omega)
  have hc2 : f H 2 < m := cap (by omega)
  have lt12 := act_strict_below_cap A m H 1 2 (by decide) hc2
  have h1 : σ 1 = 0 := odd (by omega) (by decide)
  have h2 : σ 2 = 1 := by
    have ha := (le_signature m 2 1 (by omega)).mpr (by decide)
    have hb : ¬ 2 ≤ σ 2 := fun h => (by decide : ¬ 2 % 2 ^ 2 = 0)
      ((le_signature m 2 2 (by omega)).mp h)
    omega
  have h8 : σ 8 = 3 := by
    have ha := (le_signature m 8 3 (by omega)).mpr (by decide)
    have hb : ¬ 4 ≤ σ 8 := fun h => (by decide : ¬ 8 % 2 ^ 4 = 0)
      ((le_signature m 8 4 (by omega)).mp h)
    omega
  have tσ : σ T = f H 1 := by dsimp [T]; rw [signature_mul, h2]
  have pσ : σ P = 0 := by dsimp [P]; rw [signature_mul, h1, h0]
  have uσ : σ U = f H 3 := by dsimp [U]; rw [signature_mul, h8]
  have w0 : f W 0 = f H 2 := application_at A m H 3 h0 R.a30
  have wpσ : σ ((A m).mul W P) = f H 2 := by rw [signature_mul, pσ, w0]
  have e1σ : σ E₁ = f H 1 := by
    have hh := comp_critical_left A m ((A m).mul W P) T
    rw [wpσ] at hh
    unfold congruent at hh
    rw [Nat.min_eq_left (Nat.le_of_lt hc2)] at hh
    exact (signature_agree_below (Nat.le_of_lt hc2) hh.symm (tσ ▸ lt12)).symm.trans tσ
  have eσ : σ E = f H 4 := by
    dsimp [E]
    rw [signature_mul, signature_mul, e1σ]
    dsimp [W, U]
    rw [act_application, R.a31, act_application, R.a83]
  refine ⟨(A m).mul V E, ?_, ?_⟩
  · rw [signature_mul, eσ]
    exact act_application A m H 11 4
  intro x hx z
  have p1 : f P (f H 1) = f H 2 := by dsimp [P]; rw [act_application, R.j1]
  have px : f P x < f H 2 := by
    rw [← p1]
    exact act_strict_below_cap _ _ _ _ _ hx (p1 ▸ hc2)
  have tf : f T x = x := fixes_below_signature _ _ _ _ (by rw [tσ]; exact hx)
  have uf : f U (f P x) = f P x := fixes_below_signature _ _ _ _ (by
    rw [uσ]; exact Nat.lt_of_lt_of_le px (act_mono A m H (by decide : 2 ≤ 3)))
  have wt : (A m).mul T P = W := by
    have n : (A m).mul 2 1 = 3 := by
      have hl : 512 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) large
      rw [(A m).mul_one, Nat.mod_eq_of_lt (by omega)]
    dsimp [T, P, W]
    rw [← (A m).mul_distrib, n]
  have tp : f T (f P x) = f W x := by rw [← act_application, tf, wt]
  have ep : f E₁ (f P x) = f W (f P x) := by
    dsimp [E₁]
    rw [act_composition, tp, act_application]
  let ξ := f V (f P x)
  have k0 : f ((A m).comp 11 1) 0 = 4 := by rw [act_composition, R.j0, R.k1]
  have vp : congruent m (f H 5) ((A m).mul H 15) ((A m).comp V P) := by
    have he := congruent_transport A m (residueZero k0 (by omega)) H
    rw [(A m).mul_comp] at he
    exact congruent_symm he
  have xi : ξ < f H 5 := by
    have h15 : f ((A m).mul H 15) (f H 1) = f H 5 := by rw [act_application, R.a151]
    have small : f ((A m).mul H 15) x < f H 5 := by
      rw [← h15]
      exact act_strict_below_cap A m _ _ _ hx (h15 ▸ hc)
    have e := congruent_read A m vp small
    rw [act_composition] at e
    unfold ξ
    rw [← e]
    exact small
  have dz : congruent m (f H ℓ) D V := by
    have e := congruent_transport A m hd H
    rw [(A m).mul_distrib] at e
    exact e
  have vz : f V (f H 5) = f H (f 11 5) := act_application A m H 11 5
  have vcap : f V (f H 5) < m := by rw [vz]; exact cap (by omega)
  have vxi := act_strict_below_cap A m V _ _ xi vcap
  have xD : ξ = f U (f W (f P x)) := by
    have e := congruent_read A m (congruent_symm dz)
      (show f V (f P x) < f H ℓ from Nat.lt_of_lt_of_le xi (act_mono A m H (by omega)))
    dsimp [D] at e
    exact e.trans (application_at A m U W uf rfl)
  have exi : f E ξ = f V ξ := by
    have lt : f V ξ < f H ℓ := Nat.lt_trans vxi (by
      rw [vz]; exact act_strict_below_cap _ _ _ _ _ hℓ (cap hv))
    rw [congruent_read A m (congruent_symm dz) lt, xD]
    dsimp [D, E]
    rw [act_application, act_application, ep, act_application]
  constructor
  · change f V (f V ξ) = f ((A m).mul V E) (f V ξ)
    rw [act_application, exi]
  · -- This last comparison needs a separate cap on V²(H(5)).
    exact act_strict_below_cap _ _ _ _ _ vxi htop

/-- A single actor Z agrees with V²P up to the break. Its action remains
strictly below the cap all the way to the last point. -/
theorem liftIndex (R : LiftRows A m) (hlive : f H (f 9 3) < m)
    (hx : congruent m (f 9 3) X ((A m).comp 11 11)) (xmu : f X (f 7 2) = f 9 3) :
    let V := (A m).mul H 11
    let P := (A m).mul H 1
    ∃ Z, f Z (f H 2) = f H (f 9 3) ∧
      f V (f V (f H 5)) < f Z (f H 1) ∧
      ∀ x, x < f H 1 → f Z x = f V (f V (f P x)) := by
  intro V P
  obtain ⟨L, hl, l1, l2⟩ := predecessor R
  let Z := (A m).mul H ((A m).comp X L)
  have xcap : f X (f 7 2) < m := by
    rw [xmu]
    exact Nat.lt_of_le_of_lt (le_act A m H _ (act_le _ _ _ _)) hlive
  have xlt {i : Nat} (hi : i < f 7 2) : f X i < f 9 3 := by
    rw [← xmu]
    exact act_strict_below_cap _ _ _ _ _ hi xcap
  have hmu := R.lower
  have exactX {i : Nat} (hi : i < f 7 2) : f V (f V (f H i)) = f H (f X i) := by
    have e := congruent_read A m hx (xlt hi)
    rw [act_composition] at e
    dsimp [V]
    rw [act_application, act_application, e]
  have zlast : f Z (f H 2) = f H (f 9 3) := by
    dsimp [Z]
    rw [act_application, act_composition, l2, xmu]
  refine ⟨Z, zlast, ?_, ?_⟩
  · have cap : f Z (f H 1) < m := Nat.lt_of_le_of_lt
      (act_mono A m Z (act_mono A m H (by decide : 1 ≤ 2))) (by rw [zlast]; exact hlive)
    dsimp [Z] at cap ⊢
    rw [act_application, act_composition] at cap
    rw [exactX (by omega : 5 < f 7 2), act_application, act_composition]
    have xc : f X (f L 1) < m := Nat.lt_of_le_of_lt (le_act A m H _ (act_le _ _ _ _)) cap
    exact act_strict_below_cap _ _ _ _ _ (act_strict_below_cap _ _ _ _ _ l1 xc) cap
  · have xtwo := xlt (by omega : 2 < f 7 2)
    have e := congruent_trans (compTransport A m hl X)
      (congruent_comp A m (congruent_lower hx (Nat.le_of_lt xtwo)) (congruent_refl _ _ 1))
    have eh := congruent_transport A m e H
    rw [(A m).mul_comp H ((A m).comp 11 11) 1, (A m).mul_comp H 11 11] at eh
    let W := (A m).comp ((A m).comp V V) P
    have edge : f W (f H 1) = f H (f X 2) := by
      dsimp [W, P]
      rw [act_composition, act_composition, act_application, R.j1,
        exactX (by omega : 2 < f 7 2)]
    have cap : f W (f H 1) < m := by
      rw [edge]
      exact Nat.lt_of_le_of_lt (act_mono A m H (Nat.le_of_lt xtwo)) hlive
    intro x lt
    have low := act_strict_below_cap _ _ _ _ _ lt cap
    rw [edge] at low
    have ew : f W x = f Z x := congruent_read A m (congruent_symm eh) low
    rw [← ew]
    dsimp [W]
    rw [act_composition, act_composition]

theorem liftGridOfRows {n s : Nat} {t : Nat → Nat}
    (R : LiftRows A m) (precision : LiftPrecision A m) (h0 : f H 0 = 0)
    (hlive : f H (f 9 3) < m) (grid : Grid A m n t) (start : t 0 = 0)
    (brk : t s = f H 1) (last : t n = f H 2) (hs : s ≤ n) :
    LiftData A m n s := by
  obtain ⟨X, ℓ, hx, xmu, hd, hℓ, hv⟩ := precision
  let V := (A m).mul H 11
  let P := (A m).mul H 1
  obtain ⟨Z, zlast, gap, low⟩ := R.liftIndex hlive hx xmu
  have zcap : f Z (t n) < m := by rw [last, zlast]; exact hlive
  have top := Nat.lt_of_lt_of_le gap (act_mono A m Z
    (show f H 1 ≤ t n by rw [← brk]; exact grid.mono hs (Nat.le_refl _)))
  obtain ⟨G, gs, agree⟩ := R.agreement h0 hlive (Nat.lt_trans top zcap) hd hℓ hv
  have hm := R.large
  have hmu := R.lower
  have mμ := R.mu_lt
  have k45 := act_mono A m 11 (by decide : 4 ≤ 5)
  have inc {i j : Nat} (ij : i < j) (jv : j ≤ f 9 3) : f H i < f H j :=
    act_strict_below_cap _ _ _ _ _ ij (Nat.lt_of_le_of_lt (act_mono A m H jv) hlive)
  have wp : 0 < f H 1 := by rw [← h0]; exact inc (by decide) (by omega)
  have eq0 : f Z (t 0) = f H (f 11 4) := by
    rw [start, low _ wp, application_at A m H 1 h0 R.j0, act_application,
      R.k1, act_application]
  have jq : f V (f H 2) = f H (f 7 2) := by dsimp [V]; rw [act_application, R.k2]
  have jr : f V (f H 4) = f H (f 11 4) := act_application _ _ _ _ _
  refine ⟨fun i => f Z (t i), V, G, f H 1, f H 2, f H 4, grid.map Z zcap,
    ?_, application_at A m H 11 h0 R.k0, ?_, wp, inc (by decide) (by omega),
    inc (by decide) (by omega), ?_, ?_, jr.trans eq0.symm, gs.trans eq0.symm, ?_⟩
  · dsimp [V]
    rw [signature_mul, odd (by omega) (by decide : 11 % 2 = 1), h0]
  · dsimp [V]
    rw [act_application, R.k1]
  · rw [jq]
    exact inc (by omega) (by omega)
  · rw [jq, jr]
    exact inc mμ (by omega)
  · intro i hi
    have ti : t i < f H 1 := brk ▸ grid.strict hi hs
    obtain ⟨e, lt⟩ := agree _ ti
    dsimp only
    rw [low _ ti, brk]
    exact ⟨e, by rw [← e]; exact Nat.lt_trans lt gap⟩

end LiftRows

end Q5Bounds.Q5.Lower

