import Q5Bounds.Q5.ThresholdBound

/-!
# The proof-theoretic lower bound for q(5)

Let T be ZFC with a proper class of 2-superhuge cardinals. Consider the
sentences ∃ n, δ(n) with δ bounded arithmetic that admit a T-proof of at
most f_{ε₀}(2^2046) symbols. Each has a standard witness by `q5_witness_bound`.
The least natural upper bound of their least witnesses is `maxLeastWitness`.

Assuming the first-row period ever reaches 32, `q5_theory_chain` puts
this maximum below d₆₄, q₁₃(17), q₁₁(5) and q(5), in that strict order.

The stronger theory, symbol budget and intermediate bounds are due to hzy
(hzyhhzy/laver-table-results, two-superhuge).
-/

namespace Q5Bounds
open Q5 Q5.Lower

theorem q5_theory_bound (h : ∃ d, 32 ≤ period d 1) :
    maxLeastWitness ZFCsuperTwo (Hierarchy.fastEpsilon (2^2046)) < q5 h := by
  obtain ⟨_,_,_,_,_,_,_,_,w,a,b,c⟩ := q5_theory_chain h
  exact (Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) w).trans (a.trans (b.trans c))

end Q5Bounds

#print axioms Q5Bounds.q5_theory_bound
