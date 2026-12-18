import Q5Bounds.Q5.Lower.Request
import Mathlib.Data.Nat.Find
import Mathlib.Order.Bounds.Defs

/-! # The maximum of the least numerical witnesses -/

namespace Q5Bounds.Q5.Lower

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open LaverWA0 WholenessProof RawEndpoint

/-- Each bounded existential with a proof of at most `L` symbols contributes
its least standard witness, provided it has a witness. -/
def leastWitnesses (T : Theory lang) (L : Nat) : Set Nat :=
  {n | ∃ p : Matrix, Bounded p ∧ ∃ d : Request T p, proofSize d ≤ L ∧
    IsLeast {k | witnessed p k} n}

open scoped Classical in
/-- The least natural upper bound. This gives zero for the empty set.
The fallback for an unbounded set is unreachable under `WitnessBound`. -/
noncomputable def maxLeastWitness (T : Theory lang) (L : Nat) : Nat :=
  if h : ∃ b, b ∈ upperBounds (leastWitnesses T L) then Nat.find h else 0

namespace WitnessBound

variable {T : Theory lang} {m L : Nat}

/-- Every least witness is at most `m - 1`, so the least upper bound is too. -/
theorem leastWitnesses_lt (h : WitnessBound T m L) (hm : 0 < m) :
    maxLeastWitness T L < m := by
  classical
  have upper : m - 1 ∈ upperBounds (leastWitnesses T L) := by
    rintro n ⟨p, hp, d, hd, hn⟩
    have := h.lower hp d hd (b := n) (fun _ hk => hn.2 hk)
    omega
  have bound : ∃ b, b ∈ upperBounds (leastWitnesses T L) := ⟨_, upper⟩
  rw [maxLeastWitness, dif_pos bound]
  exact Nat.lt_of_le_of_lt (Nat.find_min' bound upper) (Nat.sub_lt hm Nat.one_pos)

end WitnessBound
end Q5Bounds.Q5.Lower
