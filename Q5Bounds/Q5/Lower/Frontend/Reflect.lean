import Q5Bounds.Compiler.Calculus

/-! # Substitution commutes with abstraction of a raw witness -/
namespace Q5Bounds.Frontend
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
variable {F G : Ctx} {s : Kind}

private theorem abstractTerm (x : Expr F s) :
    (x.weakenFree Kind.raw).substituteMapped (VariableSubstitution.abstractBound (σ := language) Kind.raw)
      VariableSubstitution.abstractFreeTop = x.weakenBound Kind.raw := by
  induction x using Term.rec (motive_2 := fun k (a : Arguments language [] F k) =>
    (a.weakenFree Kind.raw).substituteMapped (VariableSubstitution.abstractBound (σ := language) Kind.raw)
      VariableSubstitution.abstractFreeTop = a.weakenBound Kind.raw) with
  | bvar i => cases i
  | fvar => rfl
  | app f a ih => exact congrArg (Term.app f) ih
  | nil => rfl
  | cons x a ih jh => exact congrArg₂ Arguments.cons ih jh

theorem subst_exists (P : Form (.raw :: G)) (σ : Actual G F) :
    inst (P.existsFreeTop Kind.raw) σ = (pullNext P σ).existsFreeTop Kind.raw := by
  simp only [inst,pullNext,Formula.substituteFree,Formula.existsFreeTop,Formula.abstractFreeTop,
    Formula.substitute,Substitution.abstractFreeTop,Substitution.free_map,Formula.substituteMapped]
  rw [Formula.substituteMapped_comp,Formula.substituteMapped_comp]
  congr 2
  funext i v
  cases v with
  | here => rfl
  | there v => exact (abstractTerm (σ v)).symm

end Q5Bounds.Frontend
