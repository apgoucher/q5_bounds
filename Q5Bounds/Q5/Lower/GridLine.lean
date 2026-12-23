import Mathlib.Data.Nat.Basic
import Mathlib.Order.Basic
import Q5Bounds.Q5.Lower.AtlasDyadic
import Q5Bounds.Q5.Lower.GridBase

/-! # Long lines inside a four-point grid

The orbit from zero through one and two later points maps a standard
dyadic line to a line at root one. It doubles a two-link line at root
zero once per step. Dropping its first link allows the remaining line
to start at any prescribed grid point strictly between one and the
chosen endpoint.
-/

namespace Q5Bounds.Q5.Lower
open FiniteTable

variable {A : BinaryFamily} {m N : Nat} {x : Nat → Nat}

namespace GridSeed

private theorem link (g : GridSeed A m N x) {i j : Nat}
    (pos : 0 < i) (hi : i < j) (endpt : j+1 ≤ N) :
    Lined A m 0 1 (x i) (x j) := by
  obtain ⟨e,sig,h₁,h₂,_⟩ := g.four pos hi (Nat.lt_succ_self j) endpt
  rw [g.zero] at sig h₁
  exact .cons e sig h₁ h₂ (g.strict hi (by omega)) (.nil (g.live (by omega)))

/-- Both versions have the same final point. Their lengths differ by
one, with the tail starting at the chosen intermediate point. -/
private theorem pair (g : GridSeed A m N x) {i j : Nat} (lo : 1 < i)
    (hi : i < j) (endpt : j+1 ≤ N) :
    ∃ t z, Lined A m 0 t 1 z ∧ Lined A m 0 (t-1) (x i) z ∧
      x j < t ∧ z ≤ x (j+1) := by
  have one := g.one (by omega)
  have pos := g.strict (show 1 < j by omega) (by omega)
  rw [one] at pos
  let l := Nat.log2 (x j)
  have left : 2^l ≤ x j := (Nat.le_log2 (by omega : x j ≠ 0)).mp le_rfl
  have right : x j < 2^(l+1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at right
  obtain ⟨Q,_,h₀,h₁,hj⟩ := g.four (by decide : 0 < 1)
    (show 1 < j by omega) (Nat.lt_succ_self j) endpt
  rw [g.zero,one] at h₀
  rw [one] at h₁
  have bound := (act_mono A m Q left).trans_eq hj
  have high := (standard_line A m l (left.trans_lt (g.live (by omega)))).map Q
    (bound.trans_lt (g.live endpt))
  rw [h₀,h₁] at high
  have first := g.link (by decide : 0 < 1) lo (by omega)
  rw [one] at first
  have tail := g.link (by omega : 0 < i) hi endpt
  have base := first.append tail
  exact ⟨_,_,base.multiply high (by decide),base.multiply_tail tail high (by decide),
    by omega,bound⟩

theorem lowLine (g : GridSeed A m N x) {j : Nat} (large : 2 < j) (endpt : j+1 ≤ N) :
    ∃ t z, Lined A m 0 t 1 z ∧ x j < t ∧ z ≤ x (j+1) := by
  obtain ⟨t,z,h,_,size,bound⟩ := g.pair (by decide : 1 < 2) large endpt
  exact ⟨t,z,h,size,bound⟩

theorem longLine (g : GridSeed A m N x) {i j : Nat} (lo : 1 ≤ i)
    (hi : i < j) (large : 2 < j) (endpt : j+2 ≤ N) :
    ∃ t z, Lined A m (x i) t (x (j+1)) z ∧ x j ≤ t ∧ z ≤ x (j+2) := by
  have initial : ∃ t z, Lined A m 0 t (x i) z ∧ x j ≤ t ∧ z ≤ x (j+1) := by
    rcases Nat.eq_or_lt_of_le lo with rfl | gt
    · obtain ⟨t,z,h,size,bound⟩ := g.lowLine large (by omega)
      rw [g.one (by omega)]
      exact ⟨t,z,h,size.le,bound⟩
    · obtain ⟨t,z,_,h,size,bound⟩ := g.pair gt hi (by omega)
      exact ⟨t-1,z,h,by omega,bound⟩
  obtain ⟨t,z,line,size,bound⟩ := initial
  obtain ⟨T,_,h₀,hi,hj⟩ := g.four (show 0 < i by omega)
    (show i < j+1 by omega) (Nat.lt_succ_self _) endpt
  rw [g.zero] at h₀
  have top := (act_mono A m T bound).trans_eq hj
  have result := line.map T (top.trans_lt (g.live endpt))
  rw [h₀,hi] at result
  exact ⟨_,_,result,size,top⟩

private theorem length_le {r t a b : Nat} (line : Lined A m r t a b) : a+t ≤ b := by
  induction line with
  | nil => exact le_rfl
  | cons _ _ _ _ _ _ ih => omega

theorem gap (g : GridSeed A m N x) {i : Nat} (lo : 3 ≤ i) (endpt : i+3 ≤ N) :
    2 ^ x (i+1) ≤ x (i+3) := by
  obtain ⟨t,z,line,size,bound⟩ := g.longLine (i := 1) (j := i+1)
    le_rfl (by omega) (by omega) endpt
  have first := g.link (i := 1) (j := i+2) (by decide) (by omega) endpt
  rw [g.one (by omega)] at line first
  have number := length_le (first.multiply line (by decide))
  rw [Nat.one_mul] at number
  have le : 2 ^ x (i+1) ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) size
  exact le.trans ((show 2 ^ t ≤ z by omega).trans bound)

end GridSeed
end Q5Bounds.Q5.Lower
