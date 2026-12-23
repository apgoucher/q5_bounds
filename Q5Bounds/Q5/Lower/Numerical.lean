import Q5Bounds.Q5.Index
import Q5Bounds.Q5.Lower.AtlasConstants

/-! The first successful table. -/

namespace Q5Bounds.Q5
open FiniteTable

theorem firstTable (h : ∃ d, 32 ≤ period d 1) : PeriodAtLeast32 (tables (q5 h)) :=
  fun _ hp => Nat.le_trans (q5_spec h).1
    ((tables (q5 h)).firstZero_le_of_zero (period_spec (q5 h) 1) hp.1 hp.2.1)

end Q5Bounds.Q5
