import Q5Bounds.Q5.Lower

/-!
# The proof-theoretic lower bound for q(5)

Let T be ZFC with a proper class of 2-superhuge cardinals. Consider the
sentences ∃ n, δ(n) with δ bounded arithmetic that admit a T-proof of at
most f_{ε₀}(2^2046) symbols. Each has a standard witness by `q5_witness_bound`.
The least natural upper bound of their least witnesses is `maxLeastWitness`.

Assuming the first-row period ever reaches 32, that maximum lies strictly
below the first index where this happens.

Both improvements are due to hzy (hzyhhzy/laver-table-results, two-superhuge).
-/

namespace Q5Bounds
open Q5 Q5.Lower

theorem q5_theory_bound (h : ∃ d, 32 ≤ period d 1) :
    maxLeastWitness ZFCsuperTwo (Hierarchy.fastEpsilon (2^2046)) < q5 h := by
  apply WitnessBound.leastWitnesses_lt (q5_witness_bound h)
  -- The table at index zero has period one.
  apply Nat.pos_of_ne_zero
  intro zero
  have big := (q5_spec h).1
  rw [zero] at big
  exact (by decide : ¬32 ≤ 1) (Nat.le_trans big
    ((tables 0).firstZero_le_of_zero (period_spec 0 1) Nat.one_pos rfl))

end Q5Bounds

#print axioms Q5Bounds.q5_theory_bound
