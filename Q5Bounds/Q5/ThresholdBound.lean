import Q5Bounds.Q5.Lower

/-! # A bound on the maximum least witness below d₆₄

Adapted from hzy's two-superhuge/lean/Two/{Endpoint,Bound}.lean in
hzyhhzy/laver-table-results. -/

namespace Q5Bounds
open FiniteTable Q5 Q5.Lower

set_option exponentiation.threshold 2048 in
/-- Use the fixed deduction of reflection in the smaller table supplied by
hzy's low diagram. Each threshold is specified by its least-index property. -/
theorem q5_theory_chain (h : ∃ d, 32 ≤ period d 1) :
    ∃ d64 q13 q11 : Nat,
      IsLeast {d | (tables d).mul (thresholdRow (tables d)) 64 ≠ 0} d64 ∧
      IsLeast {d | 2^17 ≤ period d 13} q13 ∧
      IsLeast {d | 32 ≤ period d 11} q11 ∧
      period q13 13 = 2^17 ∧ period q11 11 = 32 ∧
      maxLeastWitness ZFCsuperTwo (Hierarchy.fastEpsilon (2^2046)) + 2 < d64 ∧
      d64 < q13 ∧ q13 < q11 ∧ q11 < q5 h := by
  obtain ⟨_,d64,q13,q11,_,w,r,t,er,et,_,_,rest⟩ := q13_threshold_chain h
  refine ⟨d64,q13,q11,w,r,t,er,et,?_,rest⟩
  obtain ⟨m,pos,low,live,bound⟩ := q5_witness_table h
  have crossing : d64 = Two.Small.bound tables (q5 h) + 1 :=
    w.unique (firstWord (m := q5 h) (k := 6) live)
  have result := WitnessBound.leastWitnesses_lt
    (WitnessBound.mono bound le_rfl epsilon_le_limit) pos
  omega

end Q5Bounds
