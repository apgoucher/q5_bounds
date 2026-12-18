import Q5Bounds.Q5.Lower.Frontend.CodeForcedFinish
import Q5Bounds.Q5.Lower.Frontend.CodeRankPreload

/-! # Using shared graph deductions after the numerical split -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Vacant
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)

open CodeInduction

variable {k h : Nat}

/-- The additional seven assumptions and the two lifted parameters
are exactly those at the start of the forced decoder. -/
theorem inSetup {q : Form inputScope} (d : Deduction context q k h) :
    Deduction CodeInduction.ForcedFinish.start
      (Telescope.lift q [.num,.num]) k (h+10) := by
  have x := preload d CodeChecks.clauses
  have n : CodeChecks.clauses.length = 7 := by decide +kernel
  rw [n] at x
  change Deduction CodeChecks.opened q k (h+7) at x
  have done := shifted CodeInduction.ForcedFinish.head x
  exact done

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Vacant
end
