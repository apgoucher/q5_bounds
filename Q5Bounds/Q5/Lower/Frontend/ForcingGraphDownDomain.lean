import Q5Bounds.Q5.Lower.Frontend.ForcingGraphDownBase

/-! # A quotient graph value for every represented literal source -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up litRank)
open Compose (atRaw rConj rIff rImp rEp)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both quantified)
open VonNeumannArithmetic (ordered entry)
open SetArithmetic (three)
open Force (K Pf)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d e n : Nat}
  {x y z u v w t p a b : Idx F} {g : C F}

open RawCollect (guardRank)
open private fwd from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

open private grow rawParts from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow

open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

structure Lowering (Γ : Assumptions F) (g : C F) (a b : Idx F) (d : Nat) : Prop where
  m : Moves Γ g a d
  lawProof : D Γ (law g a b) (50010+d)
  coverage : Deduction Γ (readyA g a) 100 (100+d)
  closed : Deduction Γ (transitiveA a) 6000 (200+d)

theorem Lowering.weaken (h : Lowering Γ g a b d) (q : Form F) : Lowering (q :: Γ) g a b (d+1) :=
  ⟨h.m.weaken _,h.lawProof.weaken _,h.coverage.weaken _,h.closed.weaken _⟩

theorem Lowering.lift (h : Lowering Γ g a b d) :
    Lowering (liftHyps .raw Γ) (up g) (up a) (up b) (d+1) := by
  have i := h.coverage.lift .raw
  have j := h.closed.lift .raw
  rw [Compose.weaken,rReadyA] at i
  rw [Compose.weaken,rTransitiveA] at j
  exact ⟨h.m.lift,liftLaw h.lawProof,i,j⟩

theorem loweringOpened : Lowering opened (up classKey) (up .here) .here 0 := by
  have i := sourceEdges.lift .raw
  have j := transitiveSource.lift .raw
  rw [Compose.weaken,rReadyA] at i
  rw [Compose.weaken,rTransitiveA] at j
  exact ⟨movesOpened,entryLaw,(i.weaken _).enlarge le_rfl (by decide),
    (j.weaken _).enlarge le_rfl (by decide)⟩

def imageOf (b z : Idx F) := quantified (J (up b) (up z) .here)

theorem imageRank (b z : Idx F) : formulaRank (imageOf b z) ≤ 180 := by
  have q := rankJ (up b) (up z) .here
  simp only [imageOf,quantified,formulaRank,formulaRank_all,guardRank]
  omega

theorem rImage (ρ : VariableRenaming F G) (b z : Idx F) :
    (imageOf b z).renameFree ρ = imageOf (ρ b) (ρ z) := by
  rw [imageOf,quantified,rImp,rename_forall,rImp,rImp,rJ]; rfl

private theorem getEdge (h : Lowering Γ g a b d) (ed : d ≤ 60)
    (lt : D Γ (lit t a) 30000) :
    D Γ ((liveEdge (up g) (up t) .here).existsFreeTop Kind.raw) 30010 := by
  have v := h.coverage
  unfold readyA at v
  have k := v.allE (nm t)
  rw [atRaw,rImp,Q5Bounds.Frontend.Sets.rename_exists] at k
  apply (k.mp lt).enlarge (by exact max_le le_rfl (of_decide_eq_true rfl))
  omega

private theorem represented (h : Lowering Γ g a b d) (ed : d ≤ 70)
    (hz : H Γ z 30100) (lt : D Γ (lit t a) 30100) (ezt : D Γ (ep z t) 30100)
    (s : Deduction Γ (liveEdge g t w) 0 0) : D Γ (J b z w) 50110 := by
  unfold liveEdge at s
  have hw : H Γ w 30100 := s.right.enlarge (of_decide_eq_true rfl) (by decide)
  have r := reflexive h.m.l (by omega) hw
  have i : D Γ (raw g a z w t w) 30200 := by
    apply (lt.andI (s.left.andI (hw.andI (ezt.andI r)))).enlarge _ (by decide)
    have j := epRank z t
    have v := epRank w w
    have f : formulaRank (ScopeCalculus.edge (.fvar g) (nm t) (nm w)) = 0 := rfl
    simp only [formulaRank,litRank,guardRank,f,K]; omega
  have a' := specialise (d:=50100) (grow h.lawProof (by omega)) (grow hz) (grow hw)
  apply (a'.backward.mp (pack i)).enlarge _ (by decide)
  have j := rankJ b z w
  have o := rankStored g a z w
  simp only [formulaRank,K]; omega

theorem literalImage (h : Lowering Γ g a b d) (ed : d ≤ 60)
    (hz : H Γ z 30000) (lt : D Γ (lit t a) 30000) (ezt : D Γ (ep z t) 30000) :
    D Γ (imageOf b z) 50200 := by
  let q := liveEdge (up g) (up t) .here
  let Δ := q :: liftHyps .raw Γ
  have s : Deduction Δ q 0 0 := .hyp .here
  have eq := (ezt.lift .raw).weaken q
  rw [Compose.weaken,rEp] at eq
  have j := represented (t:=up t) (z:=up z) (w:=.here) (h.lift.weaken q) (by omega)
    (grow ((hz.lift .raw).weaken q)) (grow ((lt.lift .raw).weaken q)) (grow eq) s
  have u : D Δ ((imageOf b z).weakenFree Kind.raw) 50114 :=
    RawSeparate.freshAt (by decide) ((rankJ ..).trans (by decide))
      (s.right.enlarge (of_decide_eq_true rfl) (by decide)) j
  apply ((getEdge h ed lt).exE (q:=imageOf b z) u).enlarge _ (by decide)
  have r := imageRank b z
  have k : formulaRank (liveEdge (up g) (up t) .here) = 11 := rfl
  unfold K; omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
