-- Adapted from hzyhhzy/laver-table-results, laver_table_lower_bounds/lean/
-- LaverLowerBounds/{DyadicBasics,DyadicBounds,DyadicStep,StandardLine}.lean.
import Q5Bounds.Q5.Lower.AtlasEntrance

/-!
# The dyadic line in a finite Laver table

The proof builds the segments between consecutive powers of two.
Auxiliary triples at smaller powers supply a lower bound by induction on
residues. The flattening argument gives the corresponding exact value,
allowing the next family of triples to be constructed in the same table.
-/

namespace Q5Bounds.FiniteTable

theorem signature_pow (m r : Nat) (hr : r ≤ m) : signature m (2 ^ r) = r := by
  have hlo := (le_signature m (2 ^ r) r hr).mpr (by simp)
  have hle := signature_le m (2 ^ r)
  by_cases h : r < m
  · have hn : ¬ r + 1 ≤ signature m (2 ^ r) := by
      intro hs
      have he := (le_signature m (2 ^ r) (r + 1) (by omega)).mp hs
      have hf := (pow_mod_zero_iff r (r + 1)).mp he
      omega
    omega
  · omega

theorem act_zero (family : BinaryFamily) (m a : Nat) :
    act family m a 0 = signature m (a + 1) := by
  unfold act
  rw [Nat.pow_zero, (family m).mul_one]
  exact signature_mod_eq (by rw [Nat.mod_mod])

theorem act_distance (family : BinaryFamily) (m a : Nat) {x y : Nat}
    (hxy : x ≤ y) (hy : act family m a y < m) :
    act family m a x + (y - x) ≤ act family m a y := by
  induction y with
  | zero =>
      have : x = 0 := by omega
      subst x
      omega
  | succ y ih =>
      by_cases he : x = y + 1
      · subst x; omega
      · have hx : x ≤ y := by omega
        have hm := act_mono family m a (show y ≤ y + 1 by omega)
        have ih' := ih hx (by omega)
        have hn := act_next family m a y (by omega)
        omega

theorem act_rigid (family : BinaryFamily) (m a N : Nat)
    (h0 : act family m a 0 = N) (hN : act family m a N = 2 * N)
    (hcap : 2 * N < m) {i : Nat} (hi : i ≤ N) : act family m a i = N + i := by
  have hm := act_mono family m a hi
  have hlo := act_distance family m a (show 0 ≤ i by omega) (by omega)
  have hhi := act_distance family m a hi (by omega)
  rw [h0, Nat.sub_zero] at hlo
  omega

theorem act_gt_input (family : BinaryFamily) (m a x : Nat)
    (hs : signature m a ≤ x) (hx : x < m) : x < act family m a x := by
  by_cases hcap : act family m a x < m
  · have hmove := signature_lt_act family m a (by omega)
    have hd := act_distance family m a hs hcap
    omega
  · have := act_le family m a x; omega

/-- An attained nonsaturated critical index occupies a zero bit of the actor.
This is the finite form of Dougherty II, Lemma 2.9. -/
theorem act_residue_lt (family : BinaryFamily) (m a x : Nat)
    (hx : act family m a x < m) :
    a % 2 ^ (act family m a x + 1) < 2 ^ act family m a x := by
  let r := act family m a x
  have hr : r < m := hx
  have hp : (family m).mul a (2 ^ x) % 2 ^ (r + 1) = 2 ^ r :=
    residue_at_signature hr rfl
  rw [(family m).projection (family (r + 1)) (Nat.pow_dvd_pow 2 (by omega)),
    ← (family (r + 1)).mul_mod_left a (2 ^ x)] at hp
  have hg := (family (r + 1)).row_grows (a := a % 2 ^ (r + 1)) (b := 2 ^ x)
    (Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [hp] at hg
  rcases hg with hz | hlt
  · have := Nat.two_pow_pos r; omega
  · exact hlt

theorem act_zero_lt_of_residue (family : BinaryFamily) (m a N : Nat)
    (hNm : N ≤ m) (hres : a % 2 ^ N < 2 ^ N - 1) : act family m a 0 < N := by
  by_cases hn : N ≤ act family m a 0
  · have hz := (le_act_iff family m a 0 N hNm).mp hn
    rw [Nat.pow_zero, (family N).mul_one, ← Nat.mod_add_mod] at hz
    have hp := Nat.two_pow_pos N
    rw [Nat.mod_eq_of_lt (by omega : a % 2 ^ N + 1 < 2 ^ N)] at hz
    omega
  · omega

/-- The last residue case in the reverse induction for the dyadic chain. -/
theorem full_low_block (family : BinaryFamily) (m a N : Nat)
    (hN : 0 < N) (hcap : 2 * N < m) (hres : a % 2 ^ N = 2 ^ N - 1) :
    2 * N ≤ act family m a N ∧
      (2 ^ N < a % 2 ^ (2 * N) → 2 * N < act family m a N) := by
  have hp := Nat.two_pow_pos N
  have h0 : N ≤ act family m a 0 := by
    apply (le_act_iff family m a 0 N (by omega)).mpr
    rw [Nat.pow_zero, (family N).mul_one, ← Nat.mod_add_mod, hres]
    have he : 2 ^ N - 1 + 1 = 2 ^ N := by omega
    rw [he, Nat.mod_self]
  have lower : 2 * N ≤ act family m a N := by
    by_cases hc : act family m a N < m
    · have hd := act_distance family m a (Nat.zero_le N) hc
      omega
    · omega
  refine ⟨lower, ?_⟩
  intro hbig
  by_cases hgt : 2 * N < act family m a N
  · exact hgt
  · have heq : act family m a N = 2 * N := by omega
    have hd := act_distance family m a (Nat.zero_le N) (by omega)
    have hzero : act family m a 0 = N := by omega
    have affine : ∀ i, i ≤ N → act family m a i = N + i :=
      fun _ hi => act_rigid family m a N hzero heq hcap hi
    have residues : ∀ i, i ≤ N → a % 2 ^ (N + i) = a % 2 ^ N := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
          intro hi
          have hiN : i ≤ N := by omega
          have ha : act family m a i = N + i := affine i hiN
          have hb := act_residue_lt family m a i (by omega)
          rw [ha] at hb
          have hm := Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow 2 (show N + i ≤ N + i + 1 by omega))
          rw [Nat.mod_eq_of_lt hb] at hm
          simpa only [Nat.add_assoc] using hm.trans (ih hiN)
    have hr := residues N (Nat.le_refl _)
    rw [← Nat.two_mul, hres] at hr
    omega

theorem adjacent_crossing (f : Nat → Nat) (n target : Nat)
    (h0 : target ≤ f 0) (hn : f n < target) :
    ∃ i, i < n ∧ target ≤ f i ∧ f (i + 1) < target := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases h : f n < target
      · obtain ⟨i, hi, hlo, hhi⟩ := ih h
        exact ⟨i, by omega, hlo, hhi⟩
      · exact ⟨n, by omega, by omega, hn⟩

/-- The auxiliary critical triples used in Dougherty II, Theorem 3.1(a).
All points and actors here live in one finite table. -/
def DyadicAnchors (family : BinaryFamily) (m n : Nat) : Prop :=
  ∀ i, i < n → ∃ e,
    signature m e = 2 ^ n - 2 ^ (i + 1) ∧
    act family m e (2 ^ n - 2 ^ (i + 1)) = 2 ^ n - 2 ^ i ∧
    act family m e (2 ^ n - 2 ^ i) = 2 ^ n

def DyadicBound (family : BinaryFamily) (m N : Nat) : Prop :=
  ∀ a, a % 2 ^ N ≠ 0 →
    2 * N ≤ act family m a N ∧
    (2 ^ N < a % 2 ^ (2 * N) → 2 * N < act family m a N)

/-- The reverse-residue induction, including the strict second clause.
The only input triples are the previously constructed dyadic anchors. -/
theorem anchors_to_bound (family : BinaryFamily) (m n : Nat)
    (hcap : 2 * 2 ^ n < m) (anchors : DyadicAnchors family m n) :
    DyadicBound family m (2 ^ n) := by
  let N := 2 ^ n
  let p := 2 ^ N
  have hN : 0 < N := Nat.two_pow_pos n
  have hp : 0 < p := Nat.two_pow_pos N
  have hNm : N ≤ m := by omega
  have h2Nm : 2 * N ≤ m := by omega
  suffices main : ∀ v a, p - a % p = v → a % p ≠ 0 →
      2 * N ≤ act family m a N ∧
        (p < a % 2 ^ (2 * N) → 2 * N < act family m a N) by
    intro a ha
    exact main (p - a % p) a rfl ha
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
      intro a hv hnonzero
      have hreslt : a % p < p := Nat.mod_lt _ hp
      by_cases hlast : a % p = p - 1
      · exact full_low_block family m a N hN hcap hlast
      · have hres : a % p < p - 1 := by omega
        have hzero : act family m a 0 < N := act_zero_lt_of_residue family m a N hNm hres
        have hsig : signature m a < N := by
          by_cases hs : N ≤ signature m a
          · exact False.elim (hnonzero ((le_signature m a N hNm).mp hs))
          · omega
        have hhigh : N ≤ act family m a (N - 1) := by
          have he := act_gt_input family m a (N - 1) (by omega) (by omega)
          omega
        obtain ⟨i, hi, hstart, hroot⟩ := adjacent_crossing
          (fun i => act family m a (N - 2 ^ i)) n N
          (by simpa only [Nat.pow_zero] using hhigh)
          (by simpa only [N, Nat.sub_self] using hzero)
        obtain ⟨e, esig, eroot, enext⟩ := anchors i hi
        let b := (family m).mul a e
        have bsig : signature m b < N := by
          dsimp [b]
          rw [signature_mul, esig]
          exact hroot
        have bnz : b % p ≠ 0 := by
          intro hz
          have he := (le_signature m b N hNm).mpr hz
          omega
        have bres : a % p < b % p := by
          have hg := (family N).row_grows (a := a % p) (b := e) hreslt
          rw [(family N).mul_mod_left,
            ← (family m).projection (family N) (Nat.pow_dvd_pow 2 hNm)] at hg
          rcases hg with hz | hgt
          · exact False.elim (bnz hz)
          · exact hgt
        have hb := ih (p - b % p) (by omega) b rfl bnz
        have acted : act family m b (act family m a (N - 2 ^ i)) = act family m a N := by
          have he := act_application family m a e (N - 2 ^ i)
          rw [enext] at he
          exact he
        have hmono := act_mono family m b hstart
        rw [acted] at hmono
        refine ⟨Nat.le_trans hb.1 hmono, ?_⟩
        intro hbig
        have bnz2 : b % 2 ^ (2 * N) ≠ 0 := by
          intro hz
          have he := congrArg (fun z => z % p) hz
          rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show N ≤ 2 * N by omega)), Nat.zero_mod] at he
          exact bnz he
        have bres2 : a % 2 ^ (2 * N) < b % 2 ^ (2 * N) := by
          have hg := (family (2 * N)).row_grows (a := a % 2 ^ (2 * N)) (b := e)
            (Nat.mod_lt _ (Nat.two_pow_pos _))
          rw [(family (2 * N)).mul_mod_left,
            ← (family m).projection (family (2 * N)) (Nat.pow_dvd_pow 2 h2Nm)] at hg
          rcases hg with hz | hgt
          · exact False.elim (bnz2 hz)
          · exact hgt
        exact Nat.lt_of_lt_of_le (hb.2 (Nat.lt_trans hbig bres2)) hmono

theorem dyadic_flatten_block (family : BinaryFamily) (m N : Nat)
    (hN : 0 < N) (hcap : 2 * N < m) (bound : DyadicBound family m N)
    {r : Nat} (hr : 0 < r) (hrp : r < 2 ^ N) :
    congruent m (2 * N + 1) (2 ^ N * (r + 1)) ((family m).mul (2 ^ N * r) (2 ^ N)) := by
  let p := 2 ^ N
  have hp : 0 < p := Nat.two_pow_pos N
  have square : p * p = 2 ^ (2 * N) := by rw [Nat.two_mul, Nat.pow_add]
  have squareCap : p * p < 2 ^ m := by rw [square]; exact Nat.pow_lt_pow_right (by decide) hcap
  have prBound : p * r + p ≤ p * p := by
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left p (show r + 1 ≤ p by omega)
  have pBound : p ≤ p * p := by
    have he := Nat.mul_le_mul_left p (show 1 ≤ p by omega)
    simpa only [Nat.mul_one] using he
  have sigBase : N ≤ signature m (p * r) := by
    apply (le_signature m (p * r) N (by omega)).mpr
    exact Nat.mul_mod_right _ _
  have main : ∀ s, 0 < s → s ≤ p →
      congruent m (2 * N + 1) (p * r + s) ((family m).mul (p * r) s) := by
    intro s
    induction s with
    | zero => omega
    | succ s ih =>
        intro hs hsp
        by_cases hz : s = 0
        · subst s
          rw [(family m).mul_one, Nat.mod_eq_of_lt (by omega)]
          exact congruent_refl _ _ _
        · have hspos : 0 < s := by omega
          have hslt : s < p := by omega
          have low : (p * r + s) % p = s := by
            rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hslt]
          have high : (p * r + s) % 2 ^ (2 * N) = p * r + s := by
            rw [← square, Nat.mod_eq_of_lt (by omega)]
          have ppr : p ≤ p * r := by
            have he := Nat.mul_le_mul_left p hr
            simpa only [Nat.mul_one] using he
          have hb := (bound (p * r + s) (by rw [low]; omega)).2 (by rw [high]; omega)
          have cutoff : 2 * N + 1 ≤ act family m (p * r + s) (signature m (p * r)) := by
            have he := act_mono family m (p * r + s) sigBase
            omega
          have step := flatten_step family m (a := p * r) (word := p * r + s)
            (tail := s) (c := 1) (ih hspos (by omega)) cutoff
          rw [(family m).mul_one, Nat.mod_eq_of_lt (by omega),
            (family m).mul_one, Nat.mod_eq_of_lt (by omega)] at step
          simpa only [Nat.add_assoc] using step
  simpa only [Nat.mul_succ] using main p hp (Nat.le_refl _)

/-- The explicit next segment from the preceding reverse-residue bound.
It gives the exact nonsaturated image. -/
theorem dyadic_step (family : BinaryFamily) (m N : Nat)
    (hN : 0 < N) (hcap : 2 * N < m) (bound : DyadicBound family m N) :
    signature m (2 ^ N - 1) = 0 ∧
    act family m (2 ^ N - 1) 0 = N ∧
    act family m (2 ^ N - 1) N = 2 * N := by
  let p := 2 ^ N
  have hp : 0 < p := Nat.two_pow_pos N
  have square : p * p = 2 ^ (2 * N) := by rw [Nat.two_mul, Nat.pow_add]
  have squareCap : p * p < 2 ^ m := by rw [square]; exact Nat.pow_lt_pow_right (by decide) hcap
  have pBound : p ≤ p * p := by
    have he := Nat.mul_le_mul_left p (show 1 ≤ p by omega)
    simpa only [Nat.mul_one] using he
  have pcap : p < 2 ^ m := by omega
  have pred : p - 1 + 1 = p := by omega
  have seq : ∀ r, 0 < r → r ≤ p →
      congruent m (2 * N + 1) (p * r) ((family m).mul (p - 1) r) := by
    intro r
    induction r with
    | zero => omega
    | succ r ih =>
        intro hr hrp
        by_cases hz : r = 0
        · subst r
          rw [Nat.mul_one, (family m).mul_one, pred, Nat.mod_eq_of_lt pcap]
          exact congruent_refl _ _ _
        · have hrpos : 0 < r := by omega
          have flat := dyadic_flatten_block family m N hN hcap bound hrpos (by omega : r < p)
          have transported := congruent_mul family m (ih hrpos (by omega))
            (congruent_refl m (2 * N + 1) p)
          have combined := congruent_trans flat transported
          have recurrence := (family m).row_recurrence (p - 1) r
          rw [pred] at recurrence
          rw [← recurrence] at combined
          exact combined
  have residue := seq p hp (Nat.le_refl _)
  have sigSquare : signature m (p * p) = 2 * N := by rw [square, signature_pow m (2 * N) (by omega)]
  have eqSig := signature_agree_below (m := m) (r := 2 * N + 1) (by omega)
    (show p * p % 2 ^ (2 * N + 1) = (family m).mul (p - 1) p % 2 ^ (2 * N + 1) from
      by simpa only [congruent, Nat.min_eq_left (show 2 * N + 1 ≤ m by omega)] using residue)
    (by rw [sigSquare]; omega)
  rw [sigSquare, signature_mul, signature_pow m N (by omega)] at eqSig
  have act0 : act family m (p - 1) 0 = N := by rw [act_zero, pred, signature_pow m N (by omega)]
  have pmod : p % 2 = 0 := by
    exact (pow_mod_zero_iff N 1).mpr hN
  have sig0 : signature m (p - 1) = 0 := by
    by_cases hs : 1 ≤ signature m (p - 1)
    · have hz := (le_signature m (p - 1) 1 (by omega)).mp hs
      change (p - 1) % 2 = 0 at hz
      have ha : (p - 1 + 1) % 2 = 1 := by rw [Nat.add_mod, hz]
      rw [pred, pmod] at ha
      omega
    · omega
  exact ⟨sig0, act0, eqSig.symm⟩

/-- Simultaneous dyadic construction, proved entirely in finite tables.
The induction reconstructs the auxiliary triples after each exact segment. -/
theorem dyadic_anchors (family : BinaryFamily) (n : Nat) :
    ∀ m, 2 ^ n < m → DyadicAnchors family m n := by
  induction n with
  | zero =>
      intro m hm i hi
      omega
  | succ n ih =>
      intro m hm
      let N := 2 ^ n
      have hN : 0 < N := Nat.two_pow_pos n
      have powNext : 2 ^ (n + 1) = 2 * N := by rw [Nat.pow_succ, Nat.mul_comm]
      have hcap : 2 * N < m := by rwa [powNext] at hm
      have anchors := ih m (show 2 ^ n < m by omega)
      have bounds := anchors_to_bound family m n hcap anchors
      obtain ⟨esig, ezero, enext⟩ := dyadic_step family m N hN hcap bounds
      let e := 2 ^ N - 1
      have affine {x : Nat} (hx : x ≤ N) : act family m e x = N + x :=
        act_rigid family m e N ezero enext hcap hx
      intro i hi
      by_cases hin : i = n
      · subst i
        refine ⟨e, ?_, ?_, ?_⟩
        · simpa only [Nat.sub_self] using esig
        · have hs : 2 ^ (n + 1) - 2 ^ n = N := by rw [powNext]; omega
          simpa only [Nat.sub_self, hs] using ezero
        · have hs : 2 ^ (n + 1) - 2 ^ n = N := by rw [powNext]; omega
          rw [hs, powNext]
          exact enext
      · have hi' : i < n := by omega
        obtain ⟨b, bsig, bfirst, bnext⟩ := anchors i hi'
        have hloPow : 2 ^ (i + 1) ≤ N := Nat.pow_le_pow_right (by decide) (by omega)
        have hmidPow : 2 ^ i ≤ N := Nat.pow_le_pow_right (by decide) (by omega)
        have hroot : act family m e (N - 2 ^ (i + 1)) = 2 ^ (n + 1) - 2 ^ (i + 1) := by
          rw [affine (Nat.sub_le _ _), powNext]
          omega
        have hstart : act family m e (N - 2 ^ i) = 2 ^ (n + 1) - 2 ^ i := by
          rw [affine (Nat.sub_le _ _), powNext]
          omega
        refine ⟨(family m).mul e b, ?_, ?_, ?_⟩
        · rw [signature_mul, bsig]
          exact hroot
        · have he := act_application family m e b (N - 2 ^ (i + 1))
          rw [hroot, bfirst, hstart] at he
          exact he
        · have he := act_application family m e b (N - 2 ^ i)
          rw [hstart, bnext, enext] at he
          simpa only [powNext] using he

theorem standard_segment (family : BinaryFamily) (m n : Nat)
    (hcap : 2 ^ (n + 1) < m) :
    signature m (2 ^ (2 ^ n) - 1) = 0 ∧
    act family m (2 ^ (2 ^ n) - 1) 0 = 2 ^ n ∧
    act family m (2 ^ (2 ^ n) - 1) (2 ^ n) = 2 ^ (n + 1) := by
  have hp := Nat.two_pow_pos n
  have hc : 2 * 2 ^ n < m := by rw [Nat.pow_succ, Nat.mul_comm] at hcap; exact hcap
  have anchors := dyadic_anchors family n m (by omega)
  have result := dyadic_step family m (2 ^ n) hp hc (anchors_to_bound family m n hc anchors)
  simpa only [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2] using result

/-- The line of length `l` from `1` to `2 ^ l` at root zero, provided
the endpoint lies below the cap of the supplied table. -/
theorem standard_line (family : BinaryFamily) (m l : Nat) (hcap : 2 ^ l < m) :
    Lined family m 0 l 1 (2 ^ l) := by
  induction l with
  | zero => exact .nil hcap
  | succ l ih =>
      have hlt : 2 ^ l < 2 ^ (l + 1) := Nat.pow_lt_pow_succ (by decide)
      have first := ih (Nat.lt_trans hlt hcap)
      obtain ⟨hsig, hfirst, hnext⟩ := standard_segment family m l hcap
      have last : Lined family m 0 1 (2 ^ l) (2 ^ (l + 1)) :=
        .cons (2 ^ (2 ^ l) - 1) hsig hfirst hnext hlt (.nil hcap)
      exact first.append last

end Q5Bounds.FiniteTable
