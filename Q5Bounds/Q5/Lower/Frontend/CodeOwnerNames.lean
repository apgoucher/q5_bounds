import Q5Bounds.Q5.Lower.Frontend.CodeLocalIssue
import Q5Bounds.Frontend.Sets

/-! # The level law under the new class and the chosen owner -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Owner
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open private substAll from Q5Bounds.Q5.Lower.Frontend.CodeLocalPattern

abbrev F : Ctx := .raw :: .raw :: ext
abbrev c : Raw F := old (old (start.weakenFree Kind.cls))
abbrev selects : Form F := (below top c).conj (guard top)
abbrev belongsX : Form F := Q5Bounds.Frontend.belongs top
    ((X.weakenFree Kind.raw).weakenFree Kind.raw)
abbrev m : Form F := ScopeCalculus.member top (old top)
abbrev wanted : Form F := m.iff selects
abbrev isX : Form F := belongsX.iff selects

private theorem renameGuard {G H : Ctx} (ρ : VariableRenaming G H) :
    (guard (top : Raw (.raw::G))).renameFree (VariableRenaming.lift ρ) =
    guard (top : Raw (.raw::H)) := by
  rw [show Formula.renameFree (σ := language) (VariableRenaming.lift ρ)
    (guard (top : Raw (.raw::G))) =
      inst (guard top) (VariableSubstitution.of_renaming (VariableRenaming.lift ρ))
    from (Formula.substituteMapped_of_renaming _ _).symm]
  rw [subst_guard]
  rfl

theorem classShift :
    (classLaw (request start)).weakenFree Kind.raw = isX.forallFreeTop Kind.raw := by
  rw [classLaw,weaken_forall]
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  refine congrArg₂ Formula.iff rfl (congrArg₂ Formula.conj rfl ?_)
  change ((guard (top : Raw (.raw :: inputScope))).renameFree
    (VariableRenaming.lift (VariableRenaming.weaken Kind.cls))).renameFree
    (VariableRenaming.lift (VariableRenaming.weaken Kind.raw)) = guard top
  rw [renameGuard,renameGuard]

private abbrev orig : Pred (.raw :: inputScope) :=
  (ScopeCalculus.member top (old top)).iff
    ((below top (old (old start))).conj (guard top))

private theorem orig_eq : owner start = orig.forallFreeTop Kind.raw := by
  erw [owner,pullNext,levelPattern,substAll]
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  let t : Actual (.raw :: Two) (.raw :: .raw :: inputScope) := VariableSubstitution.liftFree (σ := language) Kind.raw
    (VariableSubstitution.liftFree Kind.raw (oneArg start))
  exact congrArg₂ Formula.iff rfl (congrArg₂ Formula.conj rfl (subst_guard top t))

theorem goalShift : (ownership start).weakenFree Kind.cls =
    (wanted.forallFreeTop Kind.raw).existsFreeTop Kind.raw := by
  change (Formula.existsFreeTop (σ := language) Kind.raw (owner start)).renameFree
    (VariableRenaming.weaken Kind.cls) = _
  rw [Q5Bounds.Frontend.Sets.rename_exists,orig_eq,rename_forall]
  apply congrArg (Formula.existsFreeTop (σ := language) Kind.raw)
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  exact congrArg₂ Formula.iff rfl (congrArg₂ Formula.conj rfl
    (renameGuard (G := .raw :: inputScope) (H := .raw :: ext) (VariableRenaming.lift (VariableRenaming.weaken Kind.cls))))

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Owner
