import Q5Bounds.Q5.Lower.Frontend.CodeCalibrate
import Q5Bounds.Q5.Lower.Frontend.CodeForceApply

/-! # The input numeral and its successor after all name parameters are bound -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawEventualStage (numeralLaw)
open RawAccessibleNames (guard)
open private Q5Bounds.Frontend.CodeInduction.Numeric.shift
  from Q5Bounds.Q5.Lower.Frontend.CodeAll

namespace Calibrate
open Root (zero succ)
variable {F : Ctx} {Γ : Assumptions F}

open ForcedFinish
open Source.Forcing.Realize.Critical.CodeChecks (opened)

private def carryLaw (B : Ctx) (h : Ref Γ (numeralLaw F)) :
    Ref (Telescope.extend Γ B) (numeralLaw _) := by
  induction B with
  | nil => exact h
  | cons s B ih => exact Q5Bounds.Frontend.CodeInduction.Numeric.shift s ih

private def carryGuard (B : Ctx) (i : Variable F Kind.num) (h : Ref Γ (guard (name i))) :
    Ref (Telescope.extend Γ B) (guard (name (GraphKit.after B i))) := by
  induction B with
  | nil => exact h
  | cons s B ih => exact Q5Bounds.Frontend.CodeInduction.Numeric.shift s ih

/-- The two fields below the seven exclusions and the input pair are
still available after opening the names, condition and readout. -/
def inputLaw (links : Form Env) : Ref (returned links) (numeralLaw Env) := by
  let n : Ref opened (numeralLaw _) :=
    .there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))
  let i : Ref ForcedFinish.start (numeralLaw base) := .there (carryLaw [.num,.num] n)
  exact .there (.there (.there (.there (.there (.there (carryLaw fields i))))))

def inputGuard (links : Form Env) : Ref (returned links) (guard (name z)) := by
  let n : Ref opened (guard (name .here)) :=
    .there (.there (.there (.there (.there (.there (.there (.there .here)))))))
  let i : Ref ForcedFinish.start (guard (name (.there (.there .here)))) := .there (carryGuard [.num,.num] _ n)
  exact .there (.there (.there (.there (.there (.there (carryGuard fields _ i))))))

end Calibrate
end Q5Bounds.Frontend.CodeInduction
end
