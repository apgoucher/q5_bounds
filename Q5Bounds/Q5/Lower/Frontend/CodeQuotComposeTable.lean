import Q5Bounds.Q5.Lower.Frontend.CodeQuotComposeMap

/-! # Ordered pairs linked by two successive edges -/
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
open private fwd from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

def between (a b : C F) (x y u : R F) : Form F :=
  (Graph.edge a x u).conj (Graph.edge b u y)

def link (a b : C F) (x y : R F) : Form F :=
  (between (up a) (up b) (up x) (up y) .here).existsFreeTop Kind.raw

def recordAt (a b : C F) (x y z : R F) : Form F :=
  (coord (nm x) (nm y) (nm z)).conj (link a b x y)

def onRow (a b : C F) (x z : R F) : Form F :=
  (recordAt (up a) (up b) (up x) .here (up z)).existsFreeTop Kind.raw

def table (a b : C F) (z : R F) : Form F :=
  (onRow (up a) (up b) .here (up z)).existsFreeTop Kind.raw

def law (a b c : C F) : Form F :=
  ((belongs top (.fvar (up c))).iff (table (up a) (up b) .here)).forallFreeTop Kind.raw

theorem rBetween (ρ : VariableRenaming F G) (a b : C F) (x y u : R F) :
    (between a b x y u).renameFree ρ = between (ρ a) (ρ b) (ρ x) (ρ y) (ρ u) := by
  simp only [between,rConj,rEdge]

theorem betweenRank (a b : C F) (x y u : R F) : formulaRank (between a b x y u) = 8 := by
  simp only [between,formulaRank,edgeRank]
  rfl

theorem rLink (ρ : VariableRenaming F G) (a b : C F) (x y : R F) :
    (link a b x y).renameFree ρ = link (ρ a) (ρ b) (ρ x) (ρ y) := by
  simp only [link,Q5Bounds.Frontend.Sets.rename_exists,rBetween]
  rfl

theorem linkRank (a b : C F) (x y : R F) : formulaRank (link a b x y) = 8 := by
  simp only [link,formulaRank_ex,betweenRank]
  rfl

theorem rRecordAt (ρ : VariableRenaming F G) (a b : C F) (x y z : R F) :
    (recordAt a b x y z).renameFree ρ = recordAt (ρ a) (ρ b) (ρ x) (ρ y) (ρ z) := by
  simp only [recordAt,rConj,rCoord,rLink]

theorem recordAtRank (a b : C F) (x y z : R F) : formulaRank (recordAt a b x y z) = 8 := by
  simp only [recordAt,formulaRank,rank_coord,linkRank]
  rfl

theorem rOnRow (ρ : VariableRenaming F G) (a b : C F) (x z : R F) :
    (onRow a b x z).renameFree ρ = onRow (ρ a) (ρ b) (ρ x) (ρ z) := by
  simp only [onRow,Q5Bounds.Frontend.Sets.rename_exists,rRecordAt]
  rfl

theorem onRowRank (a b : C F) (x z : R F) : formulaRank (onRow a b x z) = 8 := by
  simp only [onRow,formulaRank_ex,recordAtRank]
  rfl

theorem rTable (ρ : VariableRenaming F G) (a b : C F) (z : R F) :
    (table a b z).renameFree ρ = table (ρ a) (ρ b) (ρ z) := by
  simp only [table,Q5Bounds.Frontend.Sets.rename_exists,rOnRow]
  rfl

theorem tableRank (a b : C F) (z : R F) : formulaRank (table a b z) = 8 := by
  simp only [table,formulaRank_ex,onRowRank]
  rfl

theorem rLaw (ρ : VariableRenaming F G) (a b c : C F) :
    (law a b c).renameFree ρ = law (ρ a) (ρ b) (ρ c) := by
  simp only [law,rename_forall,rIff,rTable]
  rfl

theorem lawAtClass (a b : C F) :
    classLaw (table (up a) (up b) .here) =
      law (.there a) (.there b) .here := by
  unfold classLaw law
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  refine congrArg₂ Formula.iff rfl ?_
  rw [underParam,rTable]
  rfl

abbrev Pairs (Γ : Assumptions F) (d : Nat) :=
  Deduction Γ (.fromSentence RawRelationCodes.unorderedPairs) 5961 d

theorem liftPairs (s : Kind) (h : Pairs Γ d) : Pairs (liftHyps s Γ) (d+1) := by
  cases F <;> exact h.lift s

theorem liftEdge (s : Kind) (h : Deduction Γ (Graph.edge c x y) k d) :
    Deduction (liftHyps s Γ) (Graph.edge (.there c) (.there x) (.there y)) k (d+1) := by
  have t := h.lift s
  rw [weaken,rEdge] at t
  exact t

theorem liftLaw (h : Deduction Γ (law a b c) k d) :
    Deduction (liftHyps .raw Γ) (law (up a) (up b) (up c)) k (d+1) := by
  have t := h.lift .raw
  rw [weaken,rLaw] at t
  exact t

theorem useLaw (h : Deduction Γ (law a b c) 6000 200) (z : R F) :
    Deduction Γ ((belongs (nm z) (.fvar c)).iff (table a b z)) 6000 201 := by
  unfold law at h
  have t := h.allE (nm z)
  rw [atRaw,rIff,rTable] at t
  apply t.enlarge
  · simp only [formulaRank,rank_belongs,tableRank]
    decide
  · exact le_rfl

theorem join (h : Deduction Γ (Graph.edge a x u) 6000 500)
    (g : Deduction Γ (Graph.edge b u y) 6000 500) :
    Deduction Γ (link a b x y) 6000 510 := by
  let p := between (up a) (up b) (up x) (up y) .here
  have t : Deduction Γ (p.instantiateFreeTop (nm u)) 6000 505 := by
    erw [atRaw,rBetween]
    apply (h.andI g).enlarge
    · simp only [formulaRank,edgeRank]
      decide
    · decide
  apply (ex u t).enlarge
  · erw [betweenRank]
    decide
  · decide

private theorem inTable (z : R F)
    (q : Deduction Γ (coord (nm x) (nm y) (nm z)) 0 0)
    (p : Deduction Γ (link a b x y) 6000 512) :
    Deduction Γ (table a b z) 6000 520 := by
  let stepY := recordAt (up a) (up b) (up x) .here (up z)
  have h : Deduction Γ (stepY.instantiateFreeTop (nm y)) 6000 514 := by
    erw [atRaw,rRecordAt]
    apply (q.andI p).enlarge
    · simp only [formulaRank,rank_coord,linkRank]
      decide
    · decide
  let stepX := onRow (up a) (up b) .here (up z)
  have t : Deduction Γ (stepX.instantiateFreeTop (nm x)) 6000 516 := by
    erw [atRaw,rOnRow]
    apply (ex y h).enlarge
    · erw [recordAtRank]
      decide
    · decide
  apply (ex x t).enlarge
  · erw [onRowRank]
    decide
  · decide

private theorem chooseCode (h : Deduction Γ (law a b c) 6000 198)
    (p : Deduction Γ (link a b x y) 6000 510) :
    Deduction (coord (nm (up x)) (nm (up y)) top :: liftHyps .raw Γ)
      ((Graph.edge c x y).weakenFree Kind.raw) 6000 530 := by
  let q := coord (nm (up x)) (nm (up y)) top
  let Δ := q :: liftHyps .raw Γ
  have r : Deduction Δ q 0 0 := .hyp .here
  have s : Deduction Δ (link (up a) (up b) (up x) (up y)) 6000 512 := by
    have m := p.lift .raw
    rw [weaken,rLink] at m
    exact m.weaken q
  have z := (useLaw ((liftLaw h).weaken q) .here).backward.mp (inTable .here r s)
  have w : Deduction Δ (coded c x y) 6000 525 := by
    apply (r.andI z).enlarge
    · simp only [q,formulaRank,rank_coord,rank_belongs,tableRank]
      decide
    · decide
  obtain ⟨t,m,n⟩ := w
  refine ⟨t.exIHere,?_,?_⟩
  · erw [rank_exIHere,codedRank]
    exact max_le m (by decide)
  · erw [height_exIHere]
    omega

theorem insertEdge (pairs : Pairs Γ 156)
    (h : Deduction Γ (law a b c) 6000 198)
    (f : Deduction Γ (Graph.edge a x u) 6000 500)
    (g : Deduction Γ (Graph.edge b u y) 6000 500) :
    Deduction Γ (Graph.edge c x y) 6000 1510 := by
  have d := codeAt x y (pairAll_cost pairs)
  unfold codeFor at d
  apply (d.exE (q := Graph.edge c x y) (chooseCode h (join f g))).enlarge
  · simp only [rank_coord,edgeRank]
    decide
  · decide

end Compose
end Q5Bounds.Frontend.CodeInduction.Quot
end
