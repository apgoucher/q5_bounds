import Q5Bounds.Q5.Lower.Frontend.CodeRankGuard

/-! # A declaration above an arbitrary raw parameter -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.RankStep
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)

open private outerTheorem from Q5Bounds.Q5.Lower.Frontend.CodeLocalIssue

abbrev S : Ctx := .raw :: inputScope
abbrev B : Ctx := .raw :: S
abbrev D : Ctx := .cls :: S
abbrev T : Ctx := .raw :: D
abbrev base := liftHyps .raw context
abbrev X : Cls D := .fvar .here
abbrev a : Raw D := .fvar (.there .here)
abbrev mark (F : Ctx) : Pred (.raw :: F) := below top (old top)
abbrev elemX : Pred T := Q5Bounds.Frontend.belongs top
  ((X.weakenFree Kind.raw).weakenFree Kind.raw)
abbrev ownerLaw : Pred T := (child D).iff ((mark D).conj elemX)
abbrev issued : Form T :=
  (below (old a) top).conj (ownerLaw.forallFreeTop Kind.raw)

theorem issue : Deduction (liftHyps .cls base) (issued.existsFreeTop Kind.raw) 5961 136 := by
  have d := (outerTheorem.lift .raw).lift .cls
  apply (((d.allEBound a).allEBound X).allEBound X).enlarge <;> decide +kernel

abbrev law : Form D := classLaw (guarded S)
abbrev classified := law :: liftHyps .cls base
abbrev published := issued :: liftHyps .raw classified
abbrev check := liftHyps .raw published
abbrev receipt (F : Ctx) : Pred (.raw :: F) :=
  (child F).iff ((mark F).conj (guard top))

open private Local.Owner.renameGuard from Q5Bounds.Q5.Lower.Frontend.CodeOwnerNames

private theorem classShift :
    law.weakenFree Kind.raw = (elemX.iff (guard top)).forallFreeTop Kind.raw := by
  rw [law,classLaw,weaken_forall]
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  refine congrArg₂ Formula.iff rfl ?_
  change ((guard (top : Raw (.raw :: S))).renameFree
    (VariableRenaming.lift (VariableRenaming.weaken Kind.cls))).renameFree
    (VariableRenaming.lift (VariableRenaming.weaken Kind.raw)) = guard top
  rw [Local.Owner.renameGuard,Local.Owner.renameGuard]

theorem classAtChild : Deduction check (elemX.iff (guard top)) 100 4 := by
  have d : Deduction classified law 0 0 := .hyp .here
  have s := (d.lift .raw).weaken issued
  rw [classShift] at s
  apply (Owner.opened s).enlarge <;> decide +kernel

theorem declaration : Deduction published issued 0 0 := .hyp .here

theorem ownerAtChild : Deduction check ownerLaw 100 3 := by
  apply (Owner.opened declaration.right).enlarge <;> decide +kernel

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.RankStep
