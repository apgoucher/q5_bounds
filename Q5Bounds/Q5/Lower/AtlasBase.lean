-- Adapted from hzyhhzy/laver-table-results, LaverLowerBounds/{FiniteTable,Signature,FiniteCapped,FiniteCongruence}.lean.
import Q5Bounds.Q5.Lower.AtlasLines

namespace Q5Bounds.FiniteTable

section
variable {size : Nat} (T : FiniteTable size)

/-- Composition is defined by the table; it is not a new primitive operation. -/
def comp (a b : Nat) : Nat := (T.mul a (b + 1) + size - 1) % size

include T in
theorem predecessor_successor (a : Nat) :
    ((a + 1) % size + size - 1) % size = a % size := by
  have hpos := T.positive
  have h₁ : (a + 1) % size + size - 1 = (a + 1) % size + (size - 1) := by omega
  rw [h₁, Nat.mod_add_mod]
  have h₂ : a + 1 + (size - 1) = a + size := by have := T.positive; omega
  rw [h₂, Nat.add_mod_right]

theorem comp_zero (a : Nat) : T.comp a 0 = a % size := by
  unfold comp
  rw [T.mul_one]
  exact T.predecessor_successor a

theorem zero_comp (a : Nat) : T.comp 0 a = a % size := by
  unfold comp
  rw [T.zero_mul]
  exact T.predecessor_successor a

theorem comp_mod_left (a b : Nat) : T.comp (a % size) b = T.comp a b := by
  simp only [comp, T.mul_mod_left]

theorem comp_mod_right (a b : Nat) : T.comp a (b % size) = T.comp a b := by
  have he : T.mul a (b % size + 1) = T.mul a (b + 1) := by
    rw [← T.mul_mod_right a (b % size + 1), Nat.mod_add_mod, T.mul_mod_right]
  simp only [comp, he]

theorem comp_swap (a b : Nat) : T.comp a b = T.comp (T.mul a b) a := by
  unfold comp
  rw [T.row_recurrence a b]

theorem comp_one (a b : Nat) : T.mul (T.comp a b) 1 = T.mul a (b + 1) := by
  rw [T.mul_one]
  unfold comp
  rw [Nat.mod_add_mod]
  have he : T.mul a (b + 1) + size - 1 + 1 = T.mul a (b + 1) + size := by
    have := T.positive
    omega
  rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (T.mul_lt _ _)]

/-- Left translation by a composition is composition of left translations. -/
theorem comp_mul (a b c : Nat) : T.mul (T.comp a b) c = T.mul a (T.mul b c) := by
  induction c with
  | zero => rw [T.mul_zero, T.mul_zero, T.mul_zero]
  | succ c ih =>
      rw [T.row_recurrence (T.comp a b) c]
      calc
        T.mul (T.mul (T.comp a b) c) (T.comp a b + 1) =
            T.mul (T.mul (T.comp a b) c) (T.mul (T.comp a b) 1) := by
              rw [T.mul_one, T.mul_mod_right]
        _ = T.mul (T.mul a (T.mul b c)) (T.mul a (b + 1)) := by rw [ih, T.comp_one]
        _ = T.mul a (T.mul (T.mul b c) (b + 1)) := (T.mul_distrib _ _ _).symm
        _ = T.mul a (T.mul b (c + 1)) := by rw [T.row_recurrence b c]

/-- The final LL identity. Decreasing-row induction avoids cancellation of
point actions or a spurious injectivity assumption at the finite cap.
Proof pattern: Dougherty--Jech, finite-algebra construction (Section 3). -/
theorem mul_comp (a b c : Nat) :
    T.mul a (T.comp b c) = T.comp (T.mul a b) (T.mul a c) := by
  have zero_case : ∀ a c,
      T.mul a (T.comp 0 c) = T.comp (T.mul a 0) (T.mul a c) := by
    intro a c
    rw [T.zero_comp, T.mul_mod_right, T.mul_zero, T.zero_comp,
      Nat.mod_eq_of_lt (T.mul_lt a c)]
  suffices h : ∀ k b, size - b = k → b < size → ∀ a c,
      T.mul a (T.comp b c) = T.comp (T.mul a b) (T.mul a c) by
    have h' := h (size - b % size) (b % size) rfl (Nat.mod_lt _ T.positive) a c
    simpa only [T.comp_mod_left, T.mul_mod_right] using h'
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro b hkb hb a c
      have hd : T.mul a (T.comp (T.mul b c) b) =
          T.comp (T.mul a (T.mul b c)) (T.mul a b) := by
        rcases T.row_grows b c hb with hz | hgt
        · rw [hz]
          exact zero_case a b
        · have hc := T.mul_lt b c
          exact ih (size - T.mul b c) (by omega) (T.mul b c) rfl hc a b
      calc
        T.mul a (T.comp b c) = T.mul a (T.comp (T.mul b c) b) := by rw [T.comp_swap b c]
        _ = T.comp (T.mul a (T.mul b c)) (T.mul a b) := hd
        _ = T.comp (T.mul (T.mul a b) (T.mul a c)) (T.mul a b) := by rw [T.mul_distrib]
        _ = T.comp (T.mul a b) (T.mul a c) := (T.comp_swap _ _).symm

end

theorem act_composition (family : BinaryFamily) (m a b x : Nat) :
    act family m ((family m).comp a b) x = act family m a (act family m b x) := by
  unfold act
  rw [(family m).comp_mul, signature_mul]
  rfl

theorem congruent_transport (family : BinaryFamily) (m : Nat) {r a b : Nat}
    (h : congruent m r a b) (e : Nat) :
    congruent m (act family m e r) ((family m).mul e a) ((family m).mul e b) := by
  by_cases hr : r ≤ m
  · have hab : a % 2 ^ r = b % 2 ^ r := by simpa only [congruent, Nat.min_eq_left hr] using h
    let k := act family m e r
    have hk : k ≤ m := act_le family m e r
    have hz : (family k).mul e (2 ^ r) = 0 :=
      (le_act_iff family m e r k hk).mp (Nat.le_refl _)
    obtain ⟨p, hp⟩ := (family k).exists_firstZero e
    have hd : p ∣ 2 ^ r := Nat.dvd_of_mod_eq_zero (((family k).firstZero_iff_mod hp _).mp hz)
    have he := congrArg (fun x => x % p) hab
    simp only [Nat.mod_mod_of_dvd _ hd] at he
    change (family m).mul e a % 2 ^ min k m = (family m).mul e b % 2 ^ min k m
    rw [Nat.min_eq_left hk, (family m).projection (family k) (Nat.pow_dvd_pow 2 hk),
      (family m).projection (family k) (Nat.pow_dvd_pow 2 hk),
      (family k).reduce_period hp.2.1 a, (family k).reduce_period hp.2.1 b, he]
  · have hab : a % 2 ^ m = b % 2 ^ m := by
      simpa only [congruent, Nat.min_eq_right (by omega : m ≤ r)] using h
    have he : (family m).mul e a = (family m).mul e b := by
      rw [← (family m).mul_mod_right e a, ← (family m).mul_mod_right e b, hab]
    unfold congruent
    rw [he]

theorem mod_succ_injective {a b d : Nat} (hd : 0 < d)
    (h : (a + 1) % d = (b + 1) % d) : a % d = b % d := by
  have he := Nat.add_mod_eq_add_mod_right (d - 1) h
  have ha : a + 1 + (d - 1) = a + d := by omega
  have hb : b + 1 + (d - 1) = b + d := by omega
  simpa only [ha, hb, Nat.add_mod_right] using he

theorem comp_projection {big small : Nat} (T : FiniteTable big) (U : FiniteTable small)
    (hd : small ∣ big) (a b : Nat) : T.comp a b % small = U.comp a b := by
  have he := congrArg (fun v => v % small) (T.comp_one a b)
  rw [T.projection U hd, T.projection U hd, ← U.comp_one a b, U.mul_one, U.mul_one] at he
  have he' := mod_succ_injective U.positive he
  have hb : U.comp a b < small := Nat.mod_lt _ U.positive
  simpa only [Nat.mod_eq_of_lt hb] using he'

theorem congruent_refl (m r a : Nat) : congruent m r a a := rfl

theorem congruent_symm {m r a b : Nat} (h : congruent m r a b) : congruent m r b a := h.symm

theorem congruent_trans {m r a b c : Nat} (hab : congruent m r a b)
    (hbc : congruent m r b c) : congruent m r a c := hab.trans hbc

theorem congruent_lower {m r s a b : Nat} (hab : congruent m r a b) (hs : s ≤ r) :
    congruent m s a b := residue_agree_lower hab (by omega)

theorem congruent_mul (family : BinaryFamily) (m : Nat) {r a b c d : Nat}
    (hab : congruent m r a b) (hcd : congruent m r c d) :
    congruent m r ((family m).mul a c) ((family m).mul b d) := by
  let k := min r m
  change a % 2 ^ k = b % 2 ^ k at hab
  change c % 2 ^ k = d % 2 ^ k at hcd
  change (family m).mul a c % 2 ^ k = (family m).mul b d % 2 ^ k
  have hk : k ≤ m := Nat.min_le_right _ _
  rw [(family m).projection (family k) (Nat.pow_dvd_pow 2 hk),
    (family m).projection (family k) (Nat.pow_dvd_pow 2 hk),
    ← (family k).mul_mod_left a c, ← (family k).mul_mod_left b d,
    ← (family k).mul_mod_right (a % 2 ^ k) c,
    ← (family k).mul_mod_right (b % 2 ^ k) d, hab, hcd]

theorem congruent_comp (family : BinaryFamily) (m : Nat) {r a b c d : Nat}
    (hab : congruent m r a b) (hcd : congruent m r c d) :
    congruent m r ((family m).comp a c) ((family m).comp b d) := by
  let k := min r m
  change a % 2 ^ k = b % 2 ^ k at hab
  change c % 2 ^ k = d % 2 ^ k at hcd
  change (family m).comp a c % 2 ^ k = (family m).comp b d % 2 ^ k
  have hk : k ≤ m := Nat.min_le_right _ _
  rw [(family m).comp_projection (family k) (Nat.pow_dvd_pow 2 hk),
    (family m).comp_projection (family k) (Nat.pow_dvd_pow 2 hk),
    ← (family k).comp_mod_left a c, ← (family k).comp_mod_left b d,
    ← (family k).comp_mod_right (a % 2 ^ k) c,
    ← (family k).comp_mod_right (b % 2 ^ k) d, hab, hcd]

theorem app_critical (family : BinaryFamily) (m a b : Nat) :
    congruent m (signature m a) ((family m).mul a b) b := by
  have hr := signature_le m a
  have hz := (le_signature m a (signature m a) hr).mp (Nat.le_refl _)
  unfold congruent
  rw [Nat.min_eq_left hr, (family m).projection (family (signature m a)) (Nat.pow_dvd_pow 2 hr),
    ← (family (signature m a)).mul_mod_left a b, hz, (family (signature m a)).zero_mul]

theorem comp_critical_left (family : BinaryFamily) (m a b : Nat) :
    congruent m (signature m a) ((family m).comp a b) b := by
  have hr := signature_le m a
  have hz := (le_signature m a (signature m a) hr).mp (Nat.le_refl _)
  unfold congruent
  rw [Nat.min_eq_left hr, (family m).comp_projection (family (signature m a)) (Nat.pow_dvd_pow 2 hr),
    ← (family (signature m a)).comp_mod_left a b, hz, (family (signature m a)).zero_comp]

theorem comp_critical_right (family : BinaryFamily) (m a b : Nat) :
    congruent m (signature m b) ((family m).comp a b) a := by
  have hr := signature_le m b
  have hz := (le_signature m b (signature m b) hr).mp (Nat.le_refl _)
  unfold congruent
  rw [Nat.min_eq_left hr, (family m).comp_projection (family (signature m b)) (Nat.pow_dvd_pow 2 hr),
    ← (family (signature m b)).comp_mod_right a b, hz, (family (signature m b)).comp_zero]

/-- Saturated outputs are allowed in this cutoff statement. -/
theorem app_comp_congruent (family : BinaryFamily) (m a b : Nat) :
    congruent m (act family m ((family m).mul a b) (signature m a))
      ((family m).mul a b) ((family m).comp a b) := by
  rw [(family m).comp_swap a b, (family m).comp_swap ((family m).mul a b) a]
  have he := comp_critical_left family m ((family m).mul ((family m).mul a b) a) ((family m).mul a b)
  rw [signature_mul] at he
  exact congruent_symm he

theorem congruent_action_ge (family : BinaryFamily) (m : Nat) {r a b x : Nat}
    (hab : congruent m r a b) (ha : r ≤ act family m a x) : r ≤ act family m b x := by
  by_cases hb : act family m b x < r
  · have he := congruent_read family m (congruent_symm hab) hb
    omega
  · omega

/-- One step of the guarded flattening induction. The guard concerns the
actual intermediate left-associated word, not an assumed equal word. -/
theorem flatten_step (family : BinaryFamily) (m : Nat) {r a word tail c : Nat}
    (hprefix : congruent m r word ((family m).mul a tail))
    (hcut : r ≤ act family m word (signature m a)) :
    congruent m r ((family m).mul word c) ((family m).mul a ((family m).mul tail c)) := by
  have hcut' := congruent_action_ge family m hprefix hcut
  have hcomp := congruent_lower (app_comp_congruent family m a tail) hcut'
  have hword := congruent_trans hprefix hcomp
  have hfinal := congruent_mul family m hword (congruent_refl m r c)
  rw [(family m).comp_mul] at hfinal
  exact hfinal

end Q5Bounds.FiniteTable
