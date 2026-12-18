import Q5Bounds.Q5.Lower.Frontend.CodeForceMP

/-! # Specialisation to a member of the fixed set of forcing names

The raw quantifier introduces a slot before the condition. The test for
its body expects the new name after all four forcing parameters. Moving
the slot preserves the original condition, order and set of names.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line
open private read_imp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
namespace Ground
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two two_map)
open RawAccessibleNames (guard)
open private specialiseAt from Q5Bounds.Q5.Lower.Frontend.CodeForceMP

variable {X Y : Type} {r k d : Nat} {F : Ctx} {Γ : Assumptions F}

def insert (η : Fin (r+4) → X) (x : X) : Fin (r+5) → X :=
  Fin.cases (η 0) (Fin.cases (η 1) (Fin.cases (η 2) (Fin.cases (η 3)
    (Fin.cases x (η ∘ Restricted.slots)))))

theorem insert_map (f : X → Y) (η : Fin (r+4) → X) (x : X) :
    f ∘ insert η x = insert (f ∘ η) (f x) :=
  funext (Fin.cases rfl fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun l =>
    Fin.cases rfl (fun u => Fin.cases rfl (fun _ => rfl) u) l) j) i)

theorem insert_slots (η : Fin (r+4) → X) (x : X) :
    insert η x ∘ Restricted.slots = Fin.cases x (η ∘ Restricted.slots) := rfl

private def belowAll (φ : HF.Formula (r+1)) : HF.Formula (r+5) :=
  Restricted.translate atomic φ (0 : Fin (r+4)).succ (1 : Fin (r+4)).succ
    (2 : Fin (r+4)).succ (3 : Fin (r+4)).succ (Fin.cases 0 (Fin.succ ∘ Restricted.slots))

private theorem belowAllAt (φ : HF.Formula (r+1)) (η : Fin (r+4) → Raw F) (x : Raw F) :
    read (belowAll φ) (Fin.cases x η) = read (Restricted.test atomic φ) (insert η x) := by
  let f := insert (r := r) Fin.succ 0
  have eq : Fin.cases x η ∘ f = insert η x := insert_map (Fin.cases x η) Fin.succ 0
  rw [← eq,← read_rename,Restricted.test,renameTranslate]
  rfl

private def allBody (φ : HF.Formula (r+1)) : HF.Formula (r+5) :=
  .imp (.mem 0 (3 : Fin (r+4)).succ) (belowAll φ)

private theorem allBodyAt (φ : HF.Formula (r+1)) (η : Fin (r+4) → Raw F) (x : Raw F) :
    read (allBody φ) (Fin.cases x η) =
      (read (.mem 0 1) (two x (η 3))).imp (read (Restricted.test atomic φ) (insert η x)) := by
  have mem : HF.Formula.mem 0 (3 : Fin (r+4)).succ =
      rename (two 0 (3 : Fin (r+4)).succ) (.mem 0 1) := rfl
  rw [allBody,read_imp,belowAllAt,mem,read_rename,two_map]
  rfl

/-- Specialise first at the guarded name and then discharge its
membership in the name set. Both facts can be derived locally. -/
theorem forceAllAt (φ : HF.Formula (r+1)) (η : Fin (r+4) → Raw F) (x : Raw F)
    (h : Deduction Γ (read (Restricted.test atomic (.all φ)) η) k d)
    (g : Deduction Γ (guard x) k d)
    (mem : Deduction Γ (read (.mem 0 1) (two x (η 3))) k d) :
    Deduction Γ (read (Restricted.test atomic φ) (insert η x))
      (max k (formulaRank (read (Restricted.test atomic (.all φ)) η) + 1)) (d+3) := by
  have hit := specialiseAt (allBody φ) η x h g
  rw [allBodyAt] at hit
  change Deduction Γ _ (max k (formulaRank (read (.all (allBody φ)) η)+1)) _
  exact (hit.mp mem).enlarge (by omega) (by omega)

theorem forceAll (φ : HF.Formula (r+1)) (η : Fin (r+4) → Raw F) (x : Raw F)
    (h : Ref Γ (read (Restricted.test atomic (.all φ)) η))
    (g : Ref Γ (guard x)) (mem : Ref Γ (read (.mem 0 1) (two x (η 3)))) :
    Deduction Γ (read (Restricted.test atomic φ) (insert η x))
      (formulaRank (read (Restricted.test atomic (.all φ)) η) + 1) 3 :=
  (forceAllAt φ η x (.hyp h) (.hyp g) (.hyp mem)).enlarge
    (max_le (Nat.zero_le _) le_rfl) le_rfl

end Ground
end Q5Bounds.Frontend.CodeInduction.Line
end
