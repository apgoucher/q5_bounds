import Q5Bounds.Q5.Lower.Frontend.CodeUnionSeparation
import Q5Bounds.Q5.Lower.Frontend.CodeQuotMergeEdge

/-! # Reading the guarded binary relation of a Collection instance -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawCollect
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Graph (C up coded edgeRank codedRank)
open Compose (atRaw rCoord rEdge rConj rIff rImp)
open Merge (liftC)
open Force (K Pf)
open GraphKit (ambient depth)
open ForcedFinish.Link (quantified both)
open ForcedFinish.Link.Accept.Natural (ambientCost shift)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d n : Nat}
  {x y z a b t w u v : Idx F} {c l : C F}
  {P : HF.Formula (n+2)} {σ : Fin n → Idx F}

open private fwd raiseRef from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

def readAt (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (x y : Idx F) : Form F :=
  ambient P (Fin.cases (nm y) (Fin.cases (nm x) (nm ∘ σ)))

def relation (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (x y : Idx F) : Form F :=
  (guard (nm y)).conj (readAt P σ x y)

def readCode (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (z x y : Idx F) : Form F :=
  (coord (nm x) (nm y) (nm z)).imp (relation P σ x y)

def row (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (z x : Idx F) : Form F :=
  (readCode P (up ∘ σ) (up z) (up x) .here).forallFreeTop Kind.raw

def block (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (z : Idx F) : Form F :=
  (row P (up ∘ σ) (up z) .here).forallFreeTop Kind.raw

abbrev predicate (P : HF.Formula (n+2)) (σ : Fin n → Idx F) := block P (up ∘ σ) .here

def law (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (c : C F) : Form F :=
  ((belongs top (.fvar (up c))).iff (predicate P σ)).forallFreeTop Kind.raw

theorem guardRank (x : Raw F) : formulaRank (guard x) = 11 := rfl

theorem readRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (x y : Idx F) :
    formulaRank (readAt P σ x y) ≤ 378 :=
  (ambientCost P _).trans (by omega)

theorem relRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (x y : Idx F) :
    formulaRank (relation P σ x y) ≤ 378 := by
  rw [relation,formulaRank,guardRank]
  exact max_le (by decide) (readRank p ..)

theorem codeRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (z x y : Idx F) :
    formulaRank (readCode P σ z x y) ≤ 380 := by
  have h := relRank p σ x y
  rw [readCode,formulaRank,rank_coord]; omega

theorem rowRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (z x : Idx F) :
    formulaRank (row P σ z x) ≤ 382 := by
  rw [row,formulaRank_all]
  exact Nat.add_le_add_right (codeRank p ..) 2

theorem blockRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (z : Idx F) :
    formulaRank (block P σ z) ≤ 384 := by
  rw [block,formulaRank_all]
  exact Nat.add_le_add_right (rowRank p ..) 2

theorem rRead (ρ : VariableRenaming F G) (P : HF.Formula (n+2)) (σ : Fin n → Idx F)
    (x y : Idx F) :
    (readAt P σ x y).renameFree ρ = readAt P (fun i => ρ (σ i)) (ρ x) (ρ y) := by
  refine Eq.trans (Formula.substituteMapped_of_renaming ρ (readAt P σ x y)).symm ?_
  change inst (ambient P (Fin.cases (nm y) (Fin.cases (nm x) (nm ∘ σ))))
    (VariableSubstitution.of_renaming ρ) = _
  rw [Local.substAmbient]
  exact congrArg (ambient P) (funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))

theorem rRel (ρ : VariableRenaming F G) (P : HF.Formula (n+2)) (σ : Fin n → Idx F)
    (x y : Idx F) :
    (relation P σ x y).renameFree ρ = relation P (fun i => ρ (σ i)) (ρ x) (ρ y) :=
  congrArg₂ Formula.conj rfl (rRead ρ P σ x y)

theorem rCode (ρ : VariableRenaming F G) (P : HF.Formula (n+2)) (σ : Fin n → Idx F)
    (z x y : Idx F) : (readCode P σ z x y).renameFree ρ =
      readCode P (fun i => ρ (σ i)) (ρ z) (ρ x) (ρ y) :=
  congrArg₂ Formula.imp (rCoord ρ x y z) (rRel ρ P σ x y)

theorem rRow (ρ : VariableRenaming F G) (P : HF.Formula (n+2)) (σ : Fin n → Idx F)
    (z x : Idx F) : (row P σ z x).renameFree ρ = row P (fun i => ρ (σ i)) (ρ z) (ρ x) := by
  rw [row,rename_forall,rCode]
  rfl

theorem rBlock (ρ : VariableRenaming F G) (P : HF.Formula (n+2)) (σ : Fin n → Idx F)
    (z : Idx F) : (block P σ z).renameFree ρ = block P (fun i => ρ (σ i)) (ρ z) := by
  rw [block,rename_forall,rRow]
  rfl

theorem rLaw (ρ : VariableRenaming F G) (P : HF.Formula (n+2)) (σ : Fin n → Idx F)
    (c : C F) : (law P σ c).renameFree ρ = law P (fun i => ρ (σ i)) (ρ c) := by
  simp only [law,rename_forall,rIff,predicate,rBlock]
  rfl

theorem lawAtClass (P : HF.Formula (n+2)) (σ : Fin n → Idx F) :
    classLaw (predicate P σ) = law P (liftC ∘ σ) .here := by
  unfold classLaw law
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  refine congrArg₂ Formula.iff rfl ?_
  rw [underParam,predicate,rBlock]
  rfl

def raise (h : Ref Γ (law P σ c)) :
    Ref (liftHyps .raw Γ) (law P (up ∘ σ) (up c)) := by
  have t := raiseRef h
  rw [Compose.weaken,rLaw] at t
  exact t

theorem readLaw (p : depth P ≤ 90) (h : Ref Γ (law P σ c)) (q : Form (.raw :: F)) :
    Deduction (q :: liftHyps .raw Γ)
      ((belongs top (.fvar (up c))).iff (predicate P σ)) 512 1 := by
  have a : Deduction (q :: liftHyps .raw Γ) (law P (up ∘ σ) (up c)) 0 0 :=
    .hyp (.there (raise h))
  unfold law at a
  have t := a.allE (nm .here)
  rw [atRaw,rIff,predicate,rBlock] at t
  apply t.enlarge _ le_rfl
  simp only [formulaRank,rank_belongs]
  have a := blockRank p (up ∘ (up ∘ σ)) .here
  omega

private theorem useBlock (p : depth P ≤ 90) (u v : Idx F)
    (h : Deduction Γ (block P σ z) 512 4) : Deduction Γ (readCode P σ z u v) 512 6 := by
  have t : Deduction Γ (row P σ z u) 512 5 := by
    unfold block at h
    have w := h.allE (nm u)
    rw [atRaw,rRow] at w
    apply w.enlarge _ le_rfl
    exact max_le le_rfl ((Nat.add_le_add_right (rowRank p ..) 3).trans (by decide))
  unfold row at t
  have w := t.allE (nm v)
  rw [atRaw,rCode] at w
  apply w.enlarge _ le_rfl
  exact max_le le_rfl ((Nat.add_le_add_right (codeRank p ..) 3).trans (by decide))

theorem collapse (p : depth P ≤ 90) (h : Ref Γ (law P σ c)) (u v : Idx F) :
    Deduction Γ ((Graph.edge c u v).imp (relation P σ u v)) 512 16 := by
  let Δ := Graph.edge c u v :: Γ
  let Θ := coded c u v :: liftHyps .raw Δ
  have d : Deduction Δ ((coded c u v).existsFreeTop Kind.raw) 0 0 := .hyp .here
  have w : Deduction Θ (coded c u v) 0 0 := .hyp .here
  unfold coded at w
  have b : Deduction Θ (predicate P σ) 512 4 := by
    apply ((fwd (readLaw p (.there (q := Graph.edge c u v) h) (coded c u v))).mp w.right).enlarge
    · have r : formulaRank (predicate P σ) ≤ 384 := blockRank p _ _
      simp only [formulaRank,rank_coord,rank_belongs]; omega
    · decide
  have a := (useBlock p (up u) (up v) b).mp w.left
  have s : Deduction Θ ((relation P σ u v).weakenFree Kind.raw) 512 7 := by
    rw [Compose.weaken,rRel]
    apply a.enlarge _ le_rfl
    simp only [formulaRank,rank_coord,rank_belongs]; decide
  apply (d.exE (q:=relation P σ u v) s).intro.enlarge
  · have t := relRank p σ u v
    simp only [formulaRank,codedRank,edgeRank]; omega
  · decide

end Q5Bounds.Frontend.SetProof.RawCollect
end
