-- Adapted from hzy's two-superhuge/lean/Two/Diagram.lean in hzyhhzy/laver-table-results.
import Q5Bounds.Q5.Lower.Epsilon

/-! # Two-row agreement on a grid

Rows with the same image of zero agree after transport on an initial
interval. The diagram records the two agreements needed by the compiler.
-/
namespace Q5Bounds.Q5.Lower.Two
open FiniteTable
variable {F : BinaryFamily} {m : Nat}
local notation "f" => act F m
local notation "σ" => signature m
set_option quotPrecheck false
local infixl:70 " ⋆ " => (F m).mul

private theorem residue {a i : Nat} (hi : i < m) (ha : f a 0 = i) :
    congruent m (i+1) a (2^i-1) := by
  change σ (a ⋆ 1) = i at ha
  rw [(F m).mul_one] at ha
  have hh := residue_at_signature hi ha
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hi)] at hh
  unfold congruent
  rw [Nat.min_eq_left hi]
  apply mod_succ_injective (Nat.two_pow_pos _)
  rw [hh, Nat.sub_add_cancel (Nat.two_pow_pos i),
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_succ (by decide : 1 < 2))]

theorem boundary {i : Nat} (hi : i+1 ≤ m) (gen : f 1 0 = 1) :
    f (2^i-1) 1 = i+1 := by
  obtain ⟨sig,hit⟩ := LaverWA0.MoveExactCutoffAction.exactHit F (Nat.lt_succ_self i) hi
  have h : 2^(i+1)-2^i = 2^i := by rw [Nat.pow_succ]; omega
  rw [h] at sig hit
  have pr : (2^i-1) ⋆ 1 = 2^i := by
    rw [(F m).mul_one, Nat.sub_add_cancel (Nat.two_pow_pos i), Nat.mod_eq_of_lt
        (Nat.pow_lt_pow_right (by decide : 1 < 2) hi)]
  have first : f (2^i-1) 0 = i := by
    change σ ((2^i-1) ⋆ 1) = i
    rwa [pr]
  have eq := act_application F m (2^i-1) 1 0
  rw [pr,first,gen,hit] at eq
  exact eq.symm

theorem low {a b i H : Nat} (hi : i+1 < m) (ha : f a 0 = i) (hb : f b 0 = i)
    (e : f (2^i-1) 1 = i+1) (top : f H (i+1) < m)
    {x : Nat} (hx : x < f H 1) : f (H ⋆ a) x = f (H ⋆ b) x := by
  have below := act_strict_below_cap F m (H ⋆ (2^i-1)) x _ hx (by rw [act_application,e]; exact top)
  rw [act_application,e] at below
  exact (congruent_read F m (congruent_transport F m
    (congruent_symm (residue (by omega) ha)) H) below).symm.trans
      (congruent_read F m (congruent_transport F m
        (congruent_symm (residue (by omega) hb)) H) below)

def Four (F : BinaryFamily) (m n : Nat) (t : Nat → Nat) : Prop :=
  ∀ i j k l, i < j → j < k → k < l → l ≤ n →
    ∃ a, signature m a = t i ∧ act F m a (t i) = t j ∧
      act F m a (t j) = t k ∧ act F m a (t k) = t l

def skip (s i : Nat) := if i < s then i else i+1

def Diagram (F : BinaryFamily) (m n s : Nat) : Prop :=
  ∃ (z : Nat → Nat) (v q w τ r Y G : Nat), Grid F m n z ∧
      0 < v ∧ v < q ∧ q < w ∧ w < τ ∧ τ < r ∧ r < z 0 ∧
      signature m Y = 0 ∧ act F m Y 0 = q ∧ act F m Y v = w ∧ act F m Y q = τ ∧ act F m Y w = r ∧
      signature m G = r ∧ act F m G r = z 0 ∧ act F m Y r = z 0 ∧
      ∀ i, i < s → act F m ((F m).mul G Y) (z i) = act F m G (z i) ∧
        act F m ((F m).mul G G) (z i) = act F m G (z i) ∧ act F m G (z i) < z s

end Q5Bounds.Q5.Lower.Two
