import Q5Bounds.Q5.Lower.Frontend.CodeQuotComposeMap

/-! # Extending the union of the two directions of bisimilarity

The class includes every coded edge of a bisimulation, every reversed
edge, and the proposed new pair. Quantification over all readings of
one code permits direct elimination of the class membership test. -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open Graph
namespace Merge
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}
variable {c l : C F} {x y u v a b z : R F}

open private fwd raiseRef from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

abbrev liftC {s : Kind} (x : Variable F s) : Variable (.cls :: F) s := .there x

def ready (x y : R F) : Form F :=
  (packet .here (liftC x) (liftC y)).existsFreeTop Kind.cls

def either (x y : R F) := (ready x y).disj (ready y x)
def root (x y u v : R F) := (Diagonal.same x u).conj (Diagonal.same y v)
def link (x y u v : R F) := (either u v).disj (root x y u v)

def readCode (x y z u v : R F) :=
  (coord (nm u) (nm v) (nm z)).imp (link x y u v)

def row (x y z u : R F) : Form F :=
  (readCode (up x) (up y) (up z) (up u) .here).forallFreeTop Kind.raw

def block (x y z : R F) : Form F :=
  (row (up x) (up y) (up z) .here).forallFreeTop Kind.raw

abbrev predicate (x y : R F) := block (up x) (up y) .here

def law (c : C F) (x y : R F) : Form F :=
  ((belongs top (.fvar (up c))).iff (predicate x y)).forallFreeTop Kind.raw

theorem readyRank (x y : R F) : formulaRank (ready x y) = 18 := by
  rw [ready,formulaRank_ex,packetRank]; rfl

theorem eitherRank (x y : R F) : formulaRank (either x y) = 18 := by
  rw [either,formulaRank,readyRank,readyRank]; rfl

theorem rootRank (x y a b : R F) : formulaRank (root x y a b) = 0 := rfl

theorem linkRank (x y a b : R F) : formulaRank (link x y a b) = 18 := by
  rw [link,formulaRank,eitherRank,rootRank]; rfl

theorem readRank (x y z u v : R F) : formulaRank (readCode x y z u v) = 20 := by
  rw [readCode,formulaRank,rank_coord,linkRank]; rfl

theorem rowRank (x y z u : R F) : formulaRank (row x y z u) = 22 := by
  rw [row,formulaRank_all,readRank]

theorem blockRank (x y z : R F) : formulaRank (block x y z) = 24 := by
  rw [block,formulaRank_all,rowRank]

open Compose (rConj rIff rImp rEp rEdge rCoord atRaw)
variable {G : Ctx}

theorem rReady (ρ : VariableRenaming F G) (u v : R F) :
    (ready u v).renameFree ρ = ready (ρ u) (ρ v) := by
  have h := rEp ρ u v
  rw [epOpen,epOpen] at h
  exact h

theorem rEither (ρ : VariableRenaming F G) (u v : R F) :
    (either u v).renameFree ρ = either (ρ u) (ρ v) := by
  unfold either
  exact congrArg₂ Formula.disj (rReady ρ u v) (rReady ρ v u)

theorem rLink (ρ : VariableRenaming F G) (x y a b : R F) :
    (link x y a b).renameFree ρ = link (ρ x) (ρ y) (ρ a) (ρ b) :=
  congrArg₂ Formula.disj (rEither ρ a b) rfl

theorem rReadCode (ρ : VariableRenaming F G) (x y z u v : R F) :
    (readCode x y z u v).renameFree ρ = readCode (ρ x) (ρ y) (ρ z) (ρ u) (ρ v) :=
  congrArg₂ Formula.imp (rCoord ρ u v z) (rLink ρ x y u v)

theorem rRow (ρ : VariableRenaming F G) (x y z u : R F) :
    (row x y z u).renameFree ρ = row (ρ x) (ρ y) (ρ z) (ρ u) := by
  rw [row,rename_forall,rReadCode]
  rfl

theorem rBlock (ρ : VariableRenaming F G) (x y z : R F) :
    (block x y z).renameFree ρ = block (ρ x) (ρ y) (ρ z) := by
  rw [block,rename_forall,rRow]
  rfl

theorem rLaw (ρ : VariableRenaming F G) (c : C F) (x y : R F) :
    (law c x y).renameFree ρ = law (ρ c) (ρ x) (ρ y) := by
  simp only [law,rename_forall,rIff,predicate,rBlock]
  rfl

theorem lawAtClass (x y : R F) :
    classLaw (predicate x y) = law .here (liftC x) (liftC y) := by
  unfold classLaw law
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  refine congrArg₂ Formula.iff rfl ?_
  rw [underParam,predicate,rBlock]
  rfl

def raise (h : Ref Γ (law c x y)) : Ref (liftHyps .raw Γ) (law (up c) (up x) (up y)) := by
  have t := raiseRef h
  rw [Compose.weaken,rLaw] at t
  exact t

theorem readLaw (h : Ref Γ (law c x y)) (q : Form (.raw :: F)) :
    Deduction (q :: liftHyps .raw Γ)
      ((belongs top (.fvar (up c))).iff (predicate x y)) 32 1 := by
  have a : Deduction (q :: liftHyps .raw Γ) (law (up c) (up x) (up y)) 0 0 :=
    .hyp (.there (raise h))
  unfold law at a
  have t := a.allE (nm .here)
  rw [atRaw,rIff,predicate,rBlock] at t
  apply t.enlarge _ le_rfl
  simp only [formulaRank,rank_belongs,blockRank]; decide

private theorem useBlock (u v : R F) (h : Deduction Γ (block x y z) 64 4) :
    Deduction Γ (readCode x y z u v) 64 6 := by
  have t : Deduction Γ (row x y z u) 64 5 := by
    unfold block at h
    have w := h.allE (nm u)
    rw [atRaw,rRow] at w
    apply w.enlarge _ le_rfl
    rw [rowRank]; decide
  unfold row at t
  have w := t.allE (nm v)
  rw [atRaw,rReadCode] at w
  apply w.enlarge _ le_rfl
  rw [readRank]; decide

theorem collapse (h : Ref Γ (law c x y)) (u v : R F) :
    Deduction Γ ((edge c u v).imp (link x y u v)) 128 16 := by
  let Δ := edge c u v :: Γ
  let Θ := coded c u v :: liftHyps .raw Δ
  have d : Deduction Δ ((coded c u v).existsFreeTop Kind.raw) 0 0 := .hyp .here
  have w : Deduction Θ (coded c u v) 0 0 := .hyp .here
  unfold coded at w
  have b : Deduction Θ (predicate x y) 64 4 := by
    apply ((fwd (readLaw (.there (q := edge c u v) h) (coded c u v))).mp w.right).enlarge
    · simp only [formulaRank,rank_coord,rank_belongs,predicate,blockRank]; decide
    · decide
  have a := (useBlock (up u) (up v) b).mp w.left
  have s : Deduction Θ ((link x y u v).weakenFree Kind.raw) 64 7 := by
    rw [Compose.weaken,rLink]
    apply a.enlarge _ le_rfl
    simp only [formulaRank,rank_coord,rank_belongs]; decide
  apply (d.exE (q:=link x y u v) s).intro.enlarge
  · simp only [formulaRank,codedRank,edgeRank,linkRank]; decide
  · decide

end Merge
end Q5Bounds.Frontend.CodeInduction.Quot
end
