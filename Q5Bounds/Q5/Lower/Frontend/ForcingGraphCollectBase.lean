import Q5Bounds.Q5.Lower.Frontend.ForcingHeadGraph
import Q5Bounds.Q5.Lower.Frontend.CodeUnionLiteral

/-! # The predicate used to collect the raw edges of the common key

The key g is a class variable. Only the ordered pair test is interpreted
in the hereditary quotient. The variable x is a literal child of the
chosen domain, and p is a possible literal child of the new owner. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Graph (C up edgeRank litRank)
open Compose (atRaw rConj rIff rImp)
open Merge (liftC)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open VonNeumannArithmetic (ordered)
open SetArithmetic (three)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d : Nat}
  {x y p a b : Idx F} {g c l : C F}
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open private fwd raiseRef from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

def orderedAt (x y p : Idx F) : Form F :=
  ambient (ordered 0 1 2) (three (nm x) (nm y) (nm p))

def rowAt (g : C F) (x y p : Idx F) : Form F :=
  (ScopeCalculus.edge (.fvar g) (nm x) (nm y)).conj
    ((guard (nm y)).conj ((guard (nm p)).conj (orderedAt x y p)))

def candidate (g : C F) (x p : Idx F) : Form F :=
  (rowAt (up g) (up x) .here (up p)).existsFreeTop Kind.raw

def selectPair (g : C F) (a p : Idx F) : Form F :=
  ((lit .here (up a)).conj (candidate (up g) .here (up p))).existsFreeTop Kind.raw

theorem rOrderedAt (ρ : VariableRenaming F G) (x y p : Idx F) :
    (orderedAt x y p).renameFree ρ = orderedAt (ρ x) (ρ y) (ρ p) := by
  refine Eq.trans (Formula.substituteMapped_of_renaming ρ (orderedAt x y p)).symm ?_
  change inst (ambient (ordered 0 1 2) (three (nm x) (nm y) (nm p)))
    (VariableSubstitution.of_renaming ρ) = _
  rw [Local.substAmbient]
  exact congrArg (ambient (ordered 0 1 2)) (funext
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))

theorem rRowAt (ρ : VariableRenaming F G) (g : C F) (x y p : Idx F) :
    (rowAt g x y p).renameFree ρ = rowAt (ρ g) (ρ x) (ρ y) (ρ p) :=
  congrArg₂ Formula.conj rfl
    (congrArg₂ Formula.conj rfl (congrArg₂ Formula.conj rfl (rOrderedAt ρ x y p)))

theorem rCandidate (ρ : VariableRenaming F G) (g : C F) (x p : Idx F) :
    (candidate g x p).renameFree ρ = candidate (ρ g) (ρ x) (ρ p) := by
  rw [candidate,Q5Bounds.Frontend.Sets.rename_exists,rRowAt]
  rfl

theorem rSelect (ρ : VariableRenaming F G) (g : C F) (a p : Idx F) :
    (selectPair g a p).renameFree ρ = selectPair (ρ g) (ρ a) (ρ p) := by
  rw [selectPair,Q5Bounds.Frontend.Sets.rename_exists,rConj,rCandidate]
  rfl

theorem orderedRank (x y p : Idx F) : formulaRank (orderedAt x y p) ≤ 150 :=
  (ambientCost (ordered 0 1 2) _).trans (by decide +kernel)

theorem rowRank (g : C F) (x y p : Idx F) : formulaRank (rowAt g x y p) ≤ 150 := by
  rw [rowAt,formulaRank,formulaRank,formulaRank]
  exact max_le (of_decide_eq_true rfl) (max_le (of_decide_eq_true rfl)
    (max_le (of_decide_eq_true rfl) (orderedRank ..)))

theorem candidateRank (g : C F) (x p : Idx F) : formulaRank (candidate g x p) ≤ 150 := by
  rw [candidate,formulaRank_ex]
  exact max_le (by decide) (rowRank ..)

theorem selectRank (g : C F) (a p : Idx F) : formulaRank (selectPair g a p) ≤ 150 := by
  rw [selectPair,formulaRank_ex,formulaRank]
  exact max_le (by decide) (max_le (of_decide_eq_true rfl) (candidateRank ..))

end Q5Bounds.Frontend.SetProof.GraphCollect
end
