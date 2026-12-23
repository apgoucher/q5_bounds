-- Adapted from hzyhhzy/laver-table-results, LaverLowerBounds/{FiniteLines,FanSeed,
-- ShortInitialization}.lean and the two-superhuge construction.
import Q5Bounds.Tables.Actions

namespace Q5Bounds.FiniteTable

/-- A finite line consists of actual table actors, not just ordered endpoints.
The root is each actor's signature. All endpoints lie below the finite cap. -/
inductive Lined (family : BinaryFamily) (m root : Nat) : Nat → Nat → Nat → Prop
  | nil {a} : a < m → Lined family m root 0 a a
  | cons {n a b c} (owner : Nat) :
      signature m owner = root → act family m owner root = a →
      act family m owner a = b → a < b →
      Lined family m root n b c → Lined family m root (n + 1) a c

namespace Lined

variable {family : BinaryFamily} {m root n a b : Nat}

theorem endpoints (line : Lined family m root n a b) : a ≤ b ∧ b < m := by
  induction line with
  | nil h => exact ⟨Nat.le_refl _, h⟩
  | cons _ _ _ _ hab _ ih => exact ⟨Nat.le_trans (Nat.le_of_lt hab) ih.1, ih.2⟩

theorem append {n k a b c : Nat} (first : Lined family m root n a b)
    (second : Lined family m root k b c) : Lined family m root (n + k) a c := by
  induction first with
  | nil _ => simpa using second
  | cons owner hsig hroot hnext hlt _ ih =>
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        Lined.cons owner hsig hroot hnext hlt (ih second)

theorem map (line : Lined family m root n a b) (e : Nat)
    (hcap : act family m e b < m) :
    Lined family m (act family m e root) n (act family m e a) (act family m e b) := by
  induction line with
  | nil _ => exact .nil hcap
  | @cons n a b c owner hsig hroot hnext hab tail ih =>
      have ht := tail.endpoints
      have hb : act family m e b < m :=
        Nat.lt_of_le_of_lt (act_mono family m e ht.1) hcap
      apply Lined.cons ((family m).mul e owner)
      · rw [signature_mul, hsig]
      · rw [act_application, hroot]
      · rw [act_application, hnext]
      · exact act_strict_below_cap family m e a b hab hb
      · exact ih hcap

/-- One higher-root segment doubles an existing line. -/
theorem double {c owner : Nat} (line : Lined family m root n a b)
    (hroot : root < a) (hsig : signature m owner = a)
    (ha : act family m owner a = b) (hb : act family m owner b = c) (hc : c < m) :
    Lined family m root (n + n) a c := by
  have hr : act family m owner root = root :=
    fixes_below_signature family m owner root (hsig ▸ hroot)
  have mapped := line.map owner (by omega : act family m owner b < m)
  rw [hr, ha, hb] at mapped
  exact line.append mapped

/-- The finite line multiplication rule, with every image guarded below m. -/
theorem multiply {a b c t u : Nat} (base : Lined family m root t a b)
    (higher : Lined family m a u b c) (hroot : root < a) :
    Lined family m root (t * 2 ^ u) a c := by
  induction higher generalizing t with
  | nil _ => simpa using base
  | @cons n b d c owner hsig hstart hnext hlt tail ih =>
      have hd : d < m := Nat.lt_of_le_of_lt tail.endpoints.1 tail.endpoints.2
      have doubled := base.double hroot hsig hstart hnext hd
      have result := ih doubled
      have he : (t + t) * 2 ^ n = t * 2 ^ (n + 1) := by
        rw [Nat.pow_succ, Nat.add_mul, ← Nat.mul_assoc]
        omega
      rw [he] at result
      exact result

end Lined

/-- Multiplication leaves the initial line in place. Track the tail
separately so that even after doubling its first vertex stays fixed. -/
theorem Lined.multiply_tail {A : BinaryFamily} {m r a x b c t u : Nat}
    (base : Lined A m r (t+1) a b) (tail : Lined A m r t x b)
    (higher : Lined A m a u b c) (hr : r < a) :
    Lined A m r ((t + 1) * 2^u - 1) x c := by
  induction higher generalizing t with
  | nil _ => simpa using tail
  | @cons n b d c owner hsig hstart hnext _ rest ih =>
    have hd := Nat.lt_of_le_of_lt rest.endpoints.1 rest.endpoints.2
    have hr' := fixes_below_signature A m owner r (by omega)
    have more := base.map owner (by omega : act A m owner b < m)
    rw [hr', hstart, hnext] at more
    have doubled : Lined A m r (t + (t + 1) + 1) a d := by
      rw [show t + (t + 1) + 1 = (t + 1) + (t + 1) by omega]
      exact base.append more
    have extended := ih doubled (tail.append more)
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    rw [show (t + (t + 1) + 1) * 2 ^ n = (t + 1) * 2 ^ n * 2 by
      rw [show t + (t + 1) + 1 = t + 1 + (t + 1) by omega, Nat.add_mul]
      omega] at extended
    exact extended

theorem application_at (family : BinaryFamily) (m a b : Nat) {x y z : Nat}
    (ha : act family m a x = y) (hb : act family m b x = z) :
    act family m ((family m).mul a b) y = act family m a z := by
  rw [← ha, act_application, hb]
end Q5Bounds.FiniteTable
