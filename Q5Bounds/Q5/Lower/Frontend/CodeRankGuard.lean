import Q5Bounds.Q5.Lower.Frontend.CodeOwnerLogic
import Q5Bounds.Q5.Lower.Frontend.CodeOwnerNames

/-! # Introduction of accessibility from the guards of literal children -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.RankStep
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)

open private LaverWA0.RawAccessibleNames.progressive from Q5Bounds.Compiler.Heredity
open private Local.Owner.renameGuard from Q5Bounds.Q5.Lower.Frontend.CodeOwnerNames

variable {F : Ctx}

abbrev child (F : Ctx) : Pred (.raw :: F) := ScopeCalculus.member top (old top)
abbrev guarded (F : Ctx) : Pred F := guard top
abbrev guardedChildren (F : Ctx) : Pred F :=
  ((child F).imp (guard top)).forallFreeTop Kind.raw

private abbrev withClass (F : Ctx) : Ctx := .cls :: .raw :: F
private abbrev C (F : Ctx) : Cls (withClass F) := .fvar .here
private abbrev a (F : Ctx) : Raw (withClass F) := .fvar (.there .here)
private abbrev literal (F : Ctx) : Pred (withClass F) := ScopeCalculus.member top (old (a F))
private abbrev atClass (F : Ctx) : Pred (withClass F) :=
  Q5Bounds.Frontend.belongs top ((C F).weakenFree Kind.raw)
private abbrev prog (F : Ctx) : Form (withClass F) :=
  LaverWA0.RawAccessibleNames.progressive (C F)

private theorem shifted :
    (guardedChildren F).weakenFree Kind.cls =
      ((literal F).imp (guard top)).forallFreeTop Kind.raw := by
  rw [guardedChildren,weaken_forall]
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  exact congrArg₂ Formula.imp rfl
    (Local.Owner.renameGuard (G := .raw :: F) (H := withClass F) (VariableRenaming.weaken Kind.cls))

private abbrev branch (Γ : Assumptions (.raw :: F)) := prog F :: liftHyps .cls Γ
private abbrev atChild (Γ : Assumptions (.raw :: F)) := literal F :: liftHyps .raw (branch Γ)

variable {Γ : Assumptions (.raw :: F)}

private theorem readChild (d : Deduction Γ (guardedChildren F) 100 20) :
    Deduction (atChild Γ) (guard top) 100 26 := by
  have s := d.lift .cls
  rw [shifted] at s
  have h : Deduction (atChild Γ) (literal F) 0 0 := .hyp .here
  apply (((Owner.opened (s.weaken (prog F))).weaken (literal F)).mp h).enlarge
    <;> exact of_decide_eq_true rfl

private theorem inClass (d : Deduction Γ (guardedChildren F) 100 20) :
    Deduction (atChild Γ) (atClass F) 100 28 := by
  have p : Deduction (branch Γ) (prog F) 0 0 := .hyp .here
  have cp := (p.lift .raw).weaken (literal F)
  have step : Deduction (atChild Γ) (((prog F).weakenFree Kind.raw).imp (atClass F)) 100 27 := by
    apply ((readChild d).allEBound ((C F).weakenFree Kind.raw)).enlarge
      <;> exact of_decide_eq_true rfl
  exact step.mp cp

theorem guardI (d : Deduction Γ (guardedChildren F) 100 20) :
    Deduction Γ (guarded F) 100 33 := by
  have p : Deduction (branch Γ) (prog F) 0 0 := .hyp .here
  have law : Deduction (branch Γ)
      ((((literal F).imp (atClass F)).forallFreeTop Kind.raw).imp
        (Q5Bounds.Frontend.belongs (a F) (C F))) 100 1 := by
    apply (p.allEBound (a F)).enlarge <;> exact of_decide_eq_true rfl
  apply (law.mp (inClass d).intro.allI).intro.allI.enlarge <;> exact of_decide_eq_true rfl

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.RankStep
