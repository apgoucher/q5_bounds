import Q5Bounds.Compiler.Substitution

/-! Conversion at a bound variable and refutation of falsity. -/

namespace LaverWA0.MoveLive.Source

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple)

local notation "tab" => Q5Bounds.tables

variable {F : Ctx}

private theorem readTop {m : Nat} {i : Kind} (body : Formula language [i] F)
    (term : Expr F i) (ht : valueTerm term = true) (x : Tuple m F) :
    Conv tab (read (body.instantiateTop term) (empty m) x)
      (read body (cons ((arg m term ht).run x) (empty m)) x) := by
  apply read_subst tab body (.instantiateTop term)
  · exact ⟨fun j => by cases j with | here => exact ht | there => rfl,fun _ => rfl⟩
  · exact Env.ext (fun j => by cases j <;> rfl) (fun _ => rfl)

private theorem negFalse {m : Nat} (x : Tuple m F) :
    Negative (read (.falsum : Form F) (empty m) x) :=
  (negative_read (β := empty m) (σ := x) (p := .falsum) trivial).mpr id

end LaverWA0.MoveLive.Source
