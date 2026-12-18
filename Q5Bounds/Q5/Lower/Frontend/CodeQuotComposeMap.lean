import Q5Bounds.Q5.Lower.Frontend.CodeQuotDiag

/-! # Moving bisimulation predicates across binders -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open Graph
namespace Compose
variable {G : Ctx} {a b c : C F} {x y z u v w : R F}

open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open private Graph.coordMapEq from Q5Bounds.Q5.Lower.Frontend.CodeQuotDiagGraph

def replace (x : R F) : VariableRenaming (.raw :: F) F := fun {_} i =>
  match i with
  | .here => x
  | .there j => j

theorem atRaw (p : Form (.raw :: F)) (x : R F) :
    p.instantiateFreeTop (nm x) = p.renameFree (replace x) := by
  rw [show p.renameFree (replace x) =
      inst p (VariableSubstitution.of_renaming (replace x))
      from (Formula.substituteMapped_of_renaming _ _).symm]
  simp only [inst,Formula.substituteFree,Substitution.free_map,Formula.instantiateFreeTop,
    Substitution.instantiateFreeTop,Formula.substitute]
  congr 1
  funext s i
  cases i <;> rfl

theorem weaken (s : Kind) (p : Form F) :
    p.weakenFree s = p.renameFree (VariableRenaming.weaken s) := rfl

theorem rConj (ρ : VariableRenaming F G) (p q : Form F) :
    (p.conj q).renameFree ρ = (p.renameFree ρ).conj (q.renameFree ρ) := rfl

theorem rImp (ρ : VariableRenaming F G) (p q : Form F) :
    (p.imp q).renameFree ρ = (p.renameFree ρ).imp (q.renameFree ρ) := rfl

theorem rIff (ρ : VariableRenaming F G) (p q : Form F) :
    (p.iff q).renameFree ρ = (p.renameFree ρ).iff (q.renameFree ρ) := rfl

theorem rCoord (ρ : VariableRenaming F G) (x y z : R F) :
    (coord (nm x) (nm y) (nm z)).renameFree ρ =
      coord (nm (ρ x)) (nm (ρ y)) (nm (ρ z)) := by
  rw [show (coord (nm x) (nm y) (nm z)).renameFree ρ =
    inst (coord (nm x) (nm y) (nm z)) (VariableSubstitution.of_renaming ρ)
      from (Formula.substituteMapped_of_renaming _ _).symm]
  simp only [coord,inst,Formula.substituteFree,Substitution.free_map,Formula.substitute,
    Formula.substituteMapped_comp]
  apply Graph.coordMapEq <;> rfl

theorem rEdge (ρ : VariableRenaming F G) (c : C F) (x y : R F) :
    (Graph.edge c x y).renameFree ρ = Graph.edge (ρ c) (ρ x) (ρ y) := by
  rw [Graph.edge,Q5Bounds.Frontend.Sets.rename_exists]
  apply congrArg (Formula.existsFreeTop (σ := language) Kind.raw)
  exact congrArg₂ Formula.conj (rCoord (VariableRenaming.lift ρ) (up x) (up y) .here) rfl

theorem rRight (ρ : VariableRenaming F G) (c : C F) (x y : R F) :
    (rightMatch c x y).renameFree ρ = rightMatch (ρ c) (ρ x) (ρ y) := by
  simp only [rightMatch,Q5Bounds.Frontend.Sets.rename_exists,rConj,rEdge]
  rfl

theorem rLeft (ρ : VariableRenaming F G) (c : C F) (x y : R F) :
    (leftMatch c x y).renameFree ρ = leftMatch (ρ c) (ρ x) (ρ y) := by
  simp only [leftMatch,Q5Bounds.Frontend.Sets.rename_exists,rConj,rEdge]
  rfl

theorem rForth (ρ : VariableRenaming F G) (c : C F) (x y : R F) :
    (forth c x y).renameFree ρ = forth (ρ c) (ρ x) (ρ y) := by
  simp only [forth,rename_forall,rImp,rRight]
  rfl

theorem rBack (ρ : VariableRenaming F G) (c : C F) (x y : R F) :
    (back c x y).renameFree ρ = back (ρ c) (ρ x) (ρ y) := by
  simp only [back,rename_forall,rImp,rLeft]
  rfl

theorem rStep (ρ : VariableRenaming F G) (c : C F) (x y : R F) :
    (Graph.step c x y).renameFree ρ = Graph.step (ρ c) (ρ x) (ρ y) := by
  simp only [Graph.step,rImp,rConj,rEdge,rForth,rBack]

theorem rSound (ρ : VariableRenaming F G) (c : C F) :
    (sound c).renameFree ρ = sound (ρ c) := by
  simp only [Graph.sound,rename_forall,rStep]
  rfl

theorem rEp (ρ : VariableRenaming F G) (x y : R F) :
    (ep x y).renameFree ρ = ep (ρ x) (ρ y) := by
  rw [show (ep x y).renameFree ρ =
    inst (ep x y) (VariableSubstitution.of_renaming ρ)
      from (Formula.substituteMapped_of_renaming _ _).symm]
  simp only [ep,inst,Formula.substituteFree,Substitution.free_map,Formula.substitute,
    Formula.substituteMapped_comp]
  congr 1
  · funext s i
    cases i with
    | here => rfl
    | there j => cases j with | here => rfl | there i => cases i
  · funext s i
    cases i

theorem rightRank (c : C F) (u y : R F) : formulaRank (rightMatch c u y) = 8 := by
  simp only [rightMatch,formulaRank_ex,formulaRank,litRank,edgeRank]
  rfl

theorem leftRank (c : C F) (x u : R F) : formulaRank (leftMatch c x u) = 8 := by
  simp only [leftMatch,formulaRank_ex,formulaRank,litRank,edgeRank]
  rfl

theorem ex {p : Form (.raw :: F)} (x : R F)
    (h : Deduction Γ (p.instantiateFreeTop (nm x)) k d) :
    Deduction Γ (p.existsFreeTop Kind.raw) (max k (max (sortRank .raw) (formulaRank p) + 2)) (d+1) := by
  obtain ⟨a,r,t⟩ := h
  refine ⟨a.exI p (nm x),?_,?_⟩
  · rw [rank_exI]
    exact max_le_max r le_rfl
  · rw [height_exI]
    exact Nat.succ_le_succ t

end Compose
end Q5Bounds.Frontend.CodeInduction.Quot
end
