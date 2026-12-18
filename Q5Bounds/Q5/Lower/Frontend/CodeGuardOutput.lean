import Q5Bounds.Q5.Lower.Frontend.CodeAnswer

/-! # Bounding the rank of a telescope of witnesses -/
namespace Q5Bounds.Frontend.CodeInduction.Answer
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open RawAccessibleNames (guard)

variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

private theorem bound (B : Ctx) (p : Form (B ++ F)) (r : formulaRank p ≤ 28) :
    formulaRank (Telescope.witnesses F B p) ≤ 28 := by
  induction B with
  | nil => exact r
  | cons s B ih =>
    apply ih (p.existsFreeTop s)
    have h : sortRank s ≤ 1 := by cases s <;> decide
    rw [formulaRank_ex]; omega
end Q5Bounds.Frontend.CodeInduction.Answer
