import Q5Bounds.Compiler.Heredity
import Q5Bounds.Compiler.Representatives

/-! # Substitution in the hereditary domain -/
namespace Q5Bounds.Frontend
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open RawAccessibleNames (guard)

variable {F G : Ctx}

theorem subst_nameEquality (x y : Raw G) (σ : Actual G F) :
    inst (nameEquality x y) σ =
      nameEquality (x.substituteMapped VariableSubstitution.boundId σ)
        (y.substituteMapped VariableSubstitution.boundId σ) := by
  simp only [nameEquality, inst, Formula.substituteFree, Substitution.free_map, Formula.substitute]
  rw [Formula.substituteMapped_comp]
  congr 1
  funext s i
  cases i with
  | here => rfl
  | there j => cases j with
    | here => rfl
    | there k => cases k

theorem subst_quotientMember (x y : Raw G) (σ : Actual G F) :
    inst (quotientMember x y) σ =
      quotientMember (x.substituteMapped VariableSubstitution.boundId σ)
        (y.substituteMapped VariableSubstitution.boundId σ) := by
  simp only [quotientMember, inst, Formula.substituteFree, Substitution.free_map, Formula.substitute]
  rw [Formula.substituteMapped_comp]
  congr 1
  · funext s i
    cases i with
    | here => rfl
    | there j => cases j with
      | here => rfl
      | there k => cases k
  · funext s i
    cases i

private theorem abstractClass {s : Kind} (x : Expr F s) :
    (x.weakenFree Kind.cls).substituteMapped
      (VariableSubstitution.abstractBound (σ := language) Kind.cls)
      VariableSubstitution.abstractFreeTop = x.weakenBound Kind.cls := by
  induction x using Term.rec (motive_2 := fun k (a : Arguments language [] F k) =>
    (a.weakenFree Kind.cls).substituteMapped (VariableSubstitution.abstractBound (σ := language) Kind.cls)
      VariableSubstitution.abstractFreeTop = a.weakenBound Kind.cls) with
  | bvar i => cases i
  | fvar => rfl
  | app f a ih => exact congrArg (Term.app f) ih
  | nil => rfl
  | cons x a ih jh => exact congrArg₂ Arguments.cons ih jh

open private LaverWA0.RawAccessibleNames.progressive from Q5Bounds.Compiler.Heredity

private def classStep (F : Ctx) : Formula language [.cls] F :=
  (LaverWA0.RawAccessibleNames.progressive (.fvar .here)).abstractFreeTop

private theorem guard_eq (x : Raw F) :
    guard x = .forallE .cls ((classStep F).imp
      (.rel .belongs (.cons (x.weakenBound Kind.cls) (.cons (.bvar .here) .nil)))) := by
  rw [← abstractClass x]
  rfl

theorem subst_guard (x : Raw G) (σ : Actual G F) :
    inst (guard x) σ = guard (x.substituteMapped VariableSubstitution.boundId σ) := by
  rw [guard_eq, guard_eq]
  simp only [inst, Formula.substituteFree, Substitution.free_map, Formula.substitute,
    Formula.substituteMapped, Arguments.substituteMapped, Term.substituteMapped_weakenBound]
  rfl

end Q5Bounds.Frontend
