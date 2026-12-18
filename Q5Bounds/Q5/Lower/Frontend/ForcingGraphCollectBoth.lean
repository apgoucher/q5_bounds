import Q5Bounds.Q5.Lower.Frontend.ForcingGraphCollectUnary
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphRelationEncode

/-! # From a candidate edge to one inside the collected owner

The registration uses the same key for the unary test and the binary
test. Thus the small candidate promised by collection passes the
owner's descriptor with its original source as witness. -/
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

open RawCollect (packet raisePacket lowerRank guardRank low sequentAt choice)
open private RawCollect.belowAt from Q5Bounds.Q5.Lower.Frontend.CodeUnionBound

def inside (g : C F) (x b : Idx F) : Form F :=
  ((lit .here (up b)).conj (candidate (up g) (up x) .here)).existsFreeTop Kind.raw

def complete (g : C F) (a b : Idx F) : Form F :=
  ((lit .here (up a)).imp ((found (up g) .here).imp
    (inside (up g) .here (up b)))).forallFreeTop Kind.raw

theorem insideRank (g : C F) (x b : Idx F) : formulaRank (inside g x b) ≤ 150 := by
  rw [inside,formulaRank_ex,formulaRank]
  exact max_le (by decide) (max_le (Nat.zero_le _) (candidateRank ..))

theorem completeRank (g : C F) (a b : Idx F) : formulaRank (complete g a b) ≤ 384 := by
  have u := foundRank (up g) .here
  have v := insideRank (up g) .here (up b)
  simp only [complete,formulaRank_all,formulaRank,litRank]
  omega

theorem rInside (ρ : VariableRenaming F G) (g : C F) (x b : Idx F) :
    (inside g x b).renameFree ρ = inside (ρ g) (ρ x) (ρ b) := by
  rw [inside,Q5Bounds.Frontend.Sets.rename_exists,rConj,rCandidate]
  rfl

theorem rComplete (ρ : VariableRenaming F G) (g : C F) (a b : Idx F) :
    (complete g a b).renameFree ρ = complete (ρ g) (ρ a) (ρ b) := by
  simp only [complete,rename_forall,rImp,rFound,rInside]
  rfl

private theorem smallEdge (f : Ref Γ (packet a l c b))
    (h : Ref Γ (law g c)) (o : RawUnion.OrderTests Γ 130) (w : Merge.pairs Γ 153)
    (m : Ref Γ (lit x a)) (r : Ref Γ (found g x)) :
    Deduction Γ (low c x b) 6000 1607 := by
  have y := (RawCollect.belowAt f o m).andI (someEdge h w (Deduction.hyp r))
  apply ((sequentAt f x).mp y).enlarge _ (by decide)
  simp only [formulaRank,choice,formulaRank_ex,edgeRank]
  exact of_decide_eq_true rfl

theorem finishLow (f : Ref Γ (packet a l c b)) (m : Ref Γ (lit x a))
    (i : Ref Γ (marks g a l)) (h : Ref Γ (law g c))
    (r : Deduction Γ (low c x b) 6000 1607) :
    Deduction Γ (inside g x b) 6000 1608 := by
  let q := (lower .here (up b)).conj (Graph.edge (up c) (up x) .here)
  let Δ := q :: liftHyps .raw Γ
  have j : Ref Δ (law (up g) (up c)) := .there (raise h)
  have u : Ref Δ (marks (up g) (up a) (up l)) := .there (raiseMarks i)
  have w : Deduction Δ q 0 0 := .hyp .here
  have e : Deduction Δ (candidate (up g) (up x) .here) 512 17 := by
    apply ((collapse j (up x) .here).mp w.right).enlarge _ le_rfl
    simp only [formulaRank,lowerRank,edgeRank]
    decide
  have v := putLow (.there (q:=q) (raisePacket f)) u
    (w.left.enlarge (by simp only [formulaRank,lowerRank,edgeRank]; decide) le_rfl)
    (holdMark (.there (raiseRef m)) e)
  have t : Deduction Δ ((lit .here (up b)).conj (candidate (up g) (up x) .here)) 512 28 := by
    apply (v.andI e).enlarge _ le_rfl
    have k := candidateRank (up g) (up x) .here
    simp only [formulaRank,litRank]; omega
  obtain ⟨d,er,eh⟩ := t
  have s : Deduction Δ ((inside g x b).weakenFree Kind.raw) 512 29 := by
    refine ⟨d.exIHere,?_,?_⟩
    · erw [rank_exIHere]
      have k := candidateRank (up g) (up x) .here
      simp only [formulaRank,litRank,sortRank]; omega
    · erw [height_exIHere]; omega
  unfold low at r
  apply (r.exE (q:=inside g x b) s).enlarge _ (by decide)
  have t := insideRank g x b
  simp only [formulaRank,lowerRank,edgeRank]; omega

theorem completeAt (f : Ref Γ (packet a l c b)) (i : Ref Γ (marks g a l))
    (h : Ref Γ (law g c)) (o : RawUnion.OrderTests Γ 127) (w : Merge.pairs Γ 150) :
    Deduction Γ (complete g a b) 6000 1611 := by
  let m := lit .here (up a)
  let r := found (up g) .here
  let Δ := r :: m :: liftHyps .raw Γ
  have u : Ref Δ (law (up g) (up c)) := .there (.there (raise h))
  have v : Ref Δ (marks (up g) (up a) (up l)) := .there (.there (raiseMarks i))
  have j : Ref Δ (packet (up a) (up l) (up c) (up b)) := .there (.there (raisePacket f))
  have z : Ref Δ (lit .here (up a)) := .there .here
  have t := smallEdge j u ((o.lift.weaken m).weaken r)
    (((Merge.liftPairs .raw w).weaken m).weaken r) z .here
  have q := finishLow j z v u t
  apply q.intro.intro.allI.enlarge _ le_rfl
  have k := foundRank (up g) .here
  have s := insideRank (up g) .here (up b)
  simp only [m,r,formulaRank,litRank]; omega

end Q5Bounds.Frontend.SetProof.GraphCollect
end
