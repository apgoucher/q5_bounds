import Q5Bounds.Tables.Canonical
import Mathlib.Data.Nat.Find

/-! The least order at which the first-row period reaches 32. -/
namespace Q5Bounds

/-- The least positive period, defined on the constructed ordinary table. -/
noncomputable def period (d a : Nat) := Classical.choose ((tables d).exists_firstZero a)

theorem period_spec (d a : Nat) : (tables d).FirstZero a (period d a) :=
  Classical.choose_spec _

namespace Q5

/-- The least order d with first-row period at least 32, when it exists.
The table at that order has width 2^d. -/
noncomputable def q5 (h : ∃ d, 32 ≤ period d 1) : Nat := by
  classical
  exact Nat.find h

theorem q5_spec (h : ∃ d, 32 ≤ period d 1) :
    32 ≤ period (q5 h) 1 ∧ ∀ d, d < q5 h → period d 1 < 32 := by
  classical
  exact ⟨Nat.find_spec h, fun _ hd => Nat.lt_of_not_ge (Nat.find_min h hd)⟩

end Q5
end Q5Bounds
