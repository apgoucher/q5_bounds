import Q5Bounds.Q5.Lower.Frontend.ForcingGraphCollectOwner
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphPair

/-! # Every literal child of the domain has a candidate edge -/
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

open RawCollect (guardRank Inputs)
open Uniform (inputScope)
open private expose from Q5Bounds.Q5.Lower.Frontend.ForcingGraphPair

def liveEdge (g : C F) (x y : Idx F) : Form F :=
  (ScopeCalculus.edge (.fvar g) (nm x) (nm y)).conj (guard (nm y))

def ready (g : C F) (a : Idx F) : Form F :=
  ((lit .here (up a)).imp (found (up g) .here)).forallFreeTop Kind.raw

theorem readyRank (g : C F) (a : Idx F) : formulaRank (ready g a) ≤ 384 := by
  have h := foundRank (up g) .here
  simp only [ready,formulaRank_all,formulaRank,litRank]
  omega

theorem rReady (ρ : VariableRenaming F G) (g : C F) (a : Idx F) :
    (ready g a).renameFree ρ = ready (ρ g) (ρ a) := by
  rw [ready,rename_forall,rImp,rFound]
  rfl

private theorem putCandidate (h : Ref Γ (liveEdge g x y))
    (r : Ref Γ ((guard (nm p)).conj (orderedAt x y p))) :
    Deduction Γ (candidate g x p) 6000 10 := by
  have i : Deduction Γ (liveEdge g x y) 0 0 := .hyp h
  unfold liveEdge at i
  have j : Deduction Γ ((guard (nm p)).conj (orderedAt x y p)) 0 0 := .hyp r
  have e : formulaRank (ScopeCalculus.edge (.fvar g) (nm x) (nm y)) = 0 := rfl
  let body := rowAt (up g) (up x) .here (up p)
  have w : Deduction Γ (body.instantiateFreeTop (nm y)) 6000 9 := by
    rw [atRaw,rRowAt]
    apply (i.left.andI (i.right.andI j)).enlarge _ (by decide)
    have t := orderedRank x y p
    simp only [formulaRank,guardRank,e]
    omega
  obtain ⟨v,vr,vh⟩ := w
  refine ⟨.exI body (nm y) v,?_,?_⟩
  · erw [rank_exI]
    have t : formulaRank body ≤ 150 := rowRank ..
    simp only [sortRank]
    omega
  · erw [height_exI]
    omega

theorem existsAt (h : Inputs Γ d) (ed : d ≤ 14) (r : Ref Γ (liveEdge g x y))
    (gx : Deduction Γ (guard (nm x)) 6000 256) :
    Deduction Γ (found g x) 6000 831 := by
  have i : Deduction Γ (liveEdge g x y) 0 0 := .hyp r
  have gy : Deduction Γ (guard (nm y)) 6000 256 :=
    i.right.enlarge (of_decide_eq_true rfl) (by decide)
  have t := expose (orderedRank ..) (pairAmbient h ed x y gx gy)
  let q := (guard top).conj (orderedAt (up x) (up y) .here)
  let Δ := q :: liftHyps .raw Γ
  have m : Ref Δ (liveEdge (up g) (up x) (up y)) := .there (raiseRef r)
  obtain ⟨v,vr,vh⟩ := putCandidate (p:=.here) m .here
  have u : Deduction Δ ((found g x).weakenFree Kind.raw) 6000 11 := by
    refine ⟨v.exIHere,?_,?_⟩
    · erw [rank_exIHere]
      have a := candidateRank (up g) (up x) .here
      simp only [sortRank]; omega
    · erw [height_exIHere]
      omega
  apply (t.exE (q:=found g x) u).enlarge _ (by decide)
  have a := foundRank g x
  have b := orderedRank (up x) (up y) .here
  simp only [formulaRank,guardRank]
  omega

theorem fromTarget (h : Inputs Γ d) (ed : d ≤ 12)
    (r : Deduction Γ ((liveEdge (up g) (up x) .here).existsFreeTop Kind.raw) 6000 100)
    (gx : Deduction Γ (guard (nm x)) 6000 100) :
    Deduction Γ (found g x) 6000 835 := by
  let q := liveEdge (up g) (up x) .here
  let Δ := q :: liftHyps .raw Γ
  have u : Deduction Δ ((found g x).weakenFree Kind.raw) 6000 831 := by
    rw [Compose.weaken,rFound]
    exact existsAt (h.push .raw q) (by omega) (y:=.here) .here
      (((gx.lift .raw).weaken q).enlarge le_rfl (by decide))
  apply (r.exE (q:=found g x) u).enlarge _ le_rfl
  have a := foundRank g x
  have b : formulaRank (liveEdge (up g) (up x) .here) = 11 := rfl
  omega

open Local.GraphDomain (scope packet description covers holds)

abbrev classKey : C (.raw :: inputScope) := .there (.there .here)
abbrev withChild := Local.RankStep.child inputScope :: liftHyps .raw scope

theorem setupInputs : Inputs scope 2 :=
  RawCollect.inputs.push .raw packet

private theorem firstGuard : Deduction withChild (guard top) 6000 100 := by
  have h : Deduction scope packet 0 0 := .hyp .here
  have s : Deduction scope description 100 1 := h.left.enlarge (by decide +kernel) le_rfl
  have t := (Local.Owner.opened s).weaken (Local.RankStep.child inputScope)
  apply ((fwd t).mp (Deduction.hyp .here)).right.enlarge <;> decide +kernel

private theorem image : Deduction withChild holds 6000 100 := by
  have h : Deduction scope packet 0 0 := .hyp .here
  have s : Deduction scope covers 100 2 := h.right.right.enlarge (by decide +kernel) le_rfl
  have t := (Local.Owner.opened s).weaken (Local.RankStep.child inputScope)
  apply (t.mp (Deduction.hyp .here)).enlarge <;> decide +kernel

private theorem generalReady
    (i : Deduction (lit .here (up a) :: liftHyps .raw Γ) (found (up g) .here) 6000 835) :
    Deduction Γ (ready g a) 6000 837 := by
  apply i.intro.allI.enlarge _ le_rfl
  have r := foundRank (up g) .here
  simp only [formulaRank,litRank]
  omega

private theorem oneChild : Deduction withChild (found (up classKey) .here) 6000 835 :=
  fromTarget (setupInputs.push .raw (Local.RankStep.child inputScope))
    (g:=up classKey) (x:=.here) (by decide) image firstGuard

theorem domainReady : Deduction scope (ready classKey .here) 6000 837 :=
  generalReady oneChild

end Q5Bounds.Frontend.SetProof.GraphCollect
end
