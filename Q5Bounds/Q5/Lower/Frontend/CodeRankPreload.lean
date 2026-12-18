import Q5Bounds.Q5.Lower.Frontend.CodeChecks
import Q5Bounds.Q5.Lower.Frontend.CodeTuple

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

theorem preload {q : Form inputScope} (d : Deduction context q k h)
    (xs : Assumptions inputScope) : Deduction (xs ++ context) q k (h + xs.length) := by
  induction xs with
  | nil => exact d
  | cons a xs ih => exact ih.weaken a

theorem shifted {q : Form inputScope} {Δ : Assumptions inputScope}
    (p : Form ([.num,.num] ++ inputScope)) (d : Deduction Δ q k h) :
    Deduction (p :: Telescope.extend Δ [.num,.num]) (Telescope.lift q [.num,.num]) k (h+3) :=
  ((d.lift .num).lift .num).weaken p

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Vacant
end
