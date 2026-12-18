import Q5Bounds.Q5.Lower.Frontend.ForcingGraphCollectBase

/-! # Coding a binary relation with a free class parameter

At z impose the candidate test on every decoding of z as a raw
ordered pair. For the forward implication open the pair witnessing
the edge, specialize the class law to its code and then choose its
two coordinates in the universal test. The reverse implication will
use uniqueness of raw coordinates. The class parameter stays free
throughout, including under the two new raw binders.

The candidate has rank at most 150. Two universal binders and the
coordinate implication fit rank 384, so the same rank and height
allowances as for the literal collection argument suffice. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open Proof
open RawUnion (Idx)
open Graph (C up coded edgeRank codedRank)
open Compose (atRaw rCoord rIff)
open Merge (liftC)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {d : Nat}
  {x y z a b u v : Idx F} {g c : C F}

open private fwd raiseRef from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

def readCode (g : C F) (z x y : Idx F) : Form F :=
  (coord (nm x) (nm y) (nm z)).imp (candidate g x y)

def row (g : C F) (z x : Idx F) : Form F :=
  (readCode (up g) (up z) (up x) .here).forallFreeTop Kind.raw

def block (g : C F) (z : Idx F) : Form F :=
  (row (up g) (up z) .here).forallFreeTop Kind.raw

abbrev predicate (g : C F) := block (up g) .here

def law (g c : C F) : Form F :=
  ((belongs top (.fvar (up c))).iff (predicate g)).forallFreeTop Kind.raw

theorem codeRank (g : C F) (z x y : Idx F) :
    formulaRank (readCode g z x y) ≤ 380 := by
  have h := candidateRank g x y
  rw [readCode,formulaRank,rank_coord]; omega

theorem codeRowRank (g : C F) (z x : Idx F) :
    formulaRank (row g z x) ≤ 382 := by
  rw [row,formulaRank_all]
  exact Nat.add_le_add_right (codeRank ..) 2

theorem blockRank (g : C F) (z : Idx F) :
    formulaRank (block g z) ≤ 384 := by
  rw [block,formulaRank_all]
  exact Nat.add_le_add_right (codeRowRank ..) 2

theorem rCode (ρ : VariableRenaming F G) (g : C F)
    (z x y : Idx F) : (readCode g z x y).renameFree ρ =
      readCode (ρ g) (ρ z) (ρ x) (ρ y) :=
  congrArg₂ Formula.imp (rCoord ρ x y z) (rCandidate ρ g x y)

theorem rRow (ρ : VariableRenaming F G) (g : C F)
    (z x : Idx F) : (row g z x).renameFree ρ = row (ρ g) (ρ z) (ρ x) := by
  rw [row,rename_forall,rCode]
  rfl

theorem rBlock (ρ : VariableRenaming F G) (g : C F)
    (z : Idx F) : (block g z).renameFree ρ = block (ρ g) (ρ z) := by
  rw [block,rename_forall,rRow]
  rfl

theorem rLaw (ρ : VariableRenaming F G) (g c : C F) : (law g c).renameFree ρ = law (ρ g) (ρ c) := by
  simp only [law,rename_forall,rIff,predicate,rBlock]
  rfl

theorem lawAtClass (g : C F) :
    classLaw (predicate g) = law (liftC g) .here := by
  unfold classLaw law
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  refine congrArg₂ Formula.iff rfl ?_
  rw [underParam,predicate,rBlock]
  rfl

def raise (h : Ref Γ (law g c)) :
    Ref (liftHyps .raw Γ) (law (up g) (up c)) := by
  have t := raiseRef h
  rw [Compose.weaken,rLaw] at t
  exact t

theorem readLaw (h : Ref Γ (law g c)) (q : Form (.raw :: F)) :
    Deduction (q :: liftHyps .raw Γ)
      ((belongs top (.fvar (up c))).iff (predicate g)) 512 1 := by
  have a : Deduction (q :: liftHyps .raw Γ) (law (up g) (up c)) 0 0 :=
    .hyp (.there (raise h))
  unfold law at a
  have t := a.allE (nm .here)
  rw [atRaw,rIff,predicate,rBlock] at t
  apply t.enlarge _ le_rfl
  simp only [formulaRank,rank_belongs]
  have a := blockRank (up (up g)) .here
  omega

private theorem useBlock (u v : Idx F)
    (h : Deduction Γ (block g z) 512 4) : Deduction Γ (readCode g z u v) 512 6 := by
  have t : Deduction Γ (row g z u) 512 5 := by
    unfold block at h
    have w := h.allE (nm u)
    rw [atRaw,rRow] at w
    apply w.enlarge _ le_rfl
    exact max_le le_rfl ((Nat.add_le_add_right (codeRowRank ..) 3).trans (by decide))
  unfold row at t
  have w := t.allE (nm v)
  rw [atRaw,rCode] at w
  apply w.enlarge _ le_rfl
  exact max_le le_rfl ((Nat.add_le_add_right (codeRank ..) 3).trans (by decide))

theorem collapse (h : Ref Γ (law g c)) (u v : Idx F) :
    Deduction Γ ((Graph.edge c u v).imp (candidate g u v)) 512 16 := by
  let Δ := Graph.edge c u v :: Γ
  let Θ := coded c u v :: liftHyps .raw Δ
  have d : Deduction Δ ((coded c u v).existsFreeTop Kind.raw) 0 0 := .hyp .here
  have w : Deduction Θ (coded c u v) 0 0 := .hyp .here
  unfold coded at w
  have b : Deduction Θ (predicate g) 512 4 := by
    apply ((fwd (readLaw (.there (q := Graph.edge c u v) h) (coded c u v))).mp w.right).enlarge
    · have r : formulaRank (predicate g) ≤ 384 := blockRank _ _
      simp only [formulaRank,rank_coord,rank_belongs]; omega
    · decide
  have a := (useBlock (up u) (up v) b).mp w.left
  have s : Deduction Θ ((candidate g u v).weakenFree Kind.raw) 512 7 := by
    rw [Compose.weaken,rCandidate]
    apply a.enlarge _ le_rfl
    simp only [formulaRank,rank_coord,rank_belongs]; decide
  apply (d.exE (q:=candidate g u v) s).intro.enlarge
  · have t := candidateRank g u v
    simp only [formulaRank,codedRank,edgeRank]; omega
  · decide

open private RawCollect.classify from Q5Bounds.Q5.Lower.Frontend.CodeUnionLiteral

/-- Introduce the relation class while retaining the original parameter. -/
theorem withRelation {Q : Form F} (g : C F)
    (small : F.length ≤ 20) (short : Γ.length ≤ 20) (w : 100 ≤ d)
    (qr : formulaRank Q ≤ 384)
    (body : Deduction (law (liftC g) .here :: liftHyps .cls Γ)
      (Q.weakenFree Kind.cls) 6000 d) : Deduction Γ Q 6000 (d+4) := by
  refine RawCollect.classify (A:=predicate g) small short w qr (blockRank ..) ?_
  rw [lawAtClass]
  exact body

end Q5Bounds.Frontend.SetProof.GraphCollect
end
