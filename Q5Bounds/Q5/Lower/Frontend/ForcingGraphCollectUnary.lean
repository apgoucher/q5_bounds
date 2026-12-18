import Q5Bounds.Q5.Lower.Frontend.ForcingGraphCollectBase

/-! # The unary descriptor excludes extraneous edges and guards the owner -/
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

open RawCollect (packet raisePacket memberAt lowerRank guardRank)

def marks (g : C F) (a : Idx F) (l : C F) : Form F :=
  ((belongs top (.fvar (up l))).iff
    (selectPair (up g) (up a) .here)).forallFreeTop Kind.raw

def safe (g : C F) (a b : Idx F) : Form F :=
  ((lit .here (up b)).imp (selectPair (up g) (up a) .here)).forallFreeTop Kind.raw

theorem rMarks (ρ : VariableRenaming F G) (g : C F) (a : Idx F) (l : C F) :
    (marks g a l).renameFree ρ = marks (ρ g) (ρ a) (ρ l) := by
  rw [marks,rename_forall,rIff,rSelect]
  rfl

theorem rSafe (ρ : VariableRenaming F G) (g : C F) (a b : Idx F) :
    (safe g a b).renameFree ρ = safe (ρ g) (ρ a) (ρ b) := by
  rw [safe,rename_forall,rImp,rSelect]
  rfl

theorem safeRank (g : C F) (a b : Idx F) : formulaRank (safe g a b) ≤ 160 := by
  rw [safe,formulaRank_all,formulaRank,litRank]
  have r := selectRank (up g) (up a) .here
  omega

theorem marksAtClass (g : C F) (a : Idx F) :
    classLaw (selectPair (up g) (up a) .here) = marks (liftC g) (liftC a) .here := by
  unfold classLaw marks
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  refine congrArg₂ Formula.iff rfl ?_
  rw [underParam,rSelect]
  rfl

def raiseMarks (h : Ref Γ (marks g a l)) :
    Ref (liftHyps .raw Γ) (marks (up g) (up a) (up l)) := by
  have t := raiseRef h
  rw [Compose.weaken,rMarks] at t
  exact t

theorem getMark (h : Ref Γ (marks g a l)) (p : Idx F) :
    Deduction Γ ((belongs (nm p) (.fvar l)).iff (selectPair g a p)) 512 1 := by
  have t := Deduction.hyp h
  unfold marks at t
  have j := t.allE (nm p)
  rw [atRaw,rIff,rSelect] at j
  apply j.enlarge _ le_rfl
  have r := selectRank (up g) (up a) .here
  simp only [formulaRank,rank_belongs]
  omega

theorem readMark (h : Ref Γ (packet a l c b)) (i : Ref Γ (marks g a l))
    (m : Ref Γ (lit p b)) : Deduction Γ (selectPair g a p) 512 8 := by
  have t := (fwd (getMark i p)).mp ((fwd (memberAt h p)).mp (Deduction.hyp m)).right
  apply t.enlarge _ (by decide)
  refine max_le (of_decide_eq_true rfl) (max_le le_rfl ?_)
  simp only [formulaRank,rank_belongs]
  have r := selectRank g a p
  omega

theorem safeAt (h : Ref Γ (packet a l c b)) (i : Ref Γ (marks g a l)) :
    Deduction Γ (safe g a b) 512 10 := by
  let m := lit .here (up b)
  have t := readMark (.there (q:=m) (raisePacket h)) (.there (raiseMarks i)) (p:=.here) .here
  apply t.intro.allI.enlarge _ le_rfl
  simp only [m,formulaRank,litRank]
  have r := selectRank (up g) (up a) .here
  omega

theorem holdMark (m : Ref Γ (lit x a)) (r : Deduction Γ (candidate g x p) 512 17) :
    Deduction Γ (selectPair g a p) 512 20 := by
  let body := (lit .here (up a)).conj (candidate (up g) .here (up p))
  have m' : Deduction Γ (body.instantiateFreeTop (nm x)) 512 19 := by
    rw [atRaw,rConj,rCandidate]
    apply ((Deduction.hyp m).andI r).enlarge _ (by decide)
    have t := candidateRank g x p
    simp only [formulaRank,litRank]
    omega
  obtain ⟨t,tr,th⟩ := m'
  refine ⟨.exI body (nm x) t,?_,?_⟩
  · erw [rank_exI]
    have s := candidateRank (up g) .here (up p)
    simp only [body,formulaRank,sortRank,litRank]
    omega
  · erw [height_exI]; omega

theorem putLow (h : Ref Γ (packet a l c b)) (i : Ref Γ (marks g a l))
    (r : Deduction Γ (lower p b) 100 1) (s : Deduction Γ (selectPair g a p) 512 20) :
    Deduction Γ (lit p b) 512 26 := by
  have u : Deduction Γ (belongs (nm p) (.fvar l)) 512 21 := by
    apply ((getMark i p).backward.mp s).enlarge _ le_rfl
    have t := selectRank g a p
    simp only [formulaRank,rank_belongs]
    omega
  apply ((memberAt h p).backward.mp (r.andI u)).enlarge _ (by decide)
  exact of_decide_eq_true rfl

private theorem candidateGuard (h : Deduction Γ (candidate g x p) 512 1) :
    Deduction Γ (guard (nm p)) 512 8 := by
  let q := rowAt (up g) (up x) .here (up p)
  have w : Deduction (q :: liftHyps .raw Γ) q 0 0 := .hyp .here
  have s : Deduction (q :: liftHyps .raw Γ) ((guard (nm p)).weakenFree Kind.raw) 512 3 := by
    unfold q rowAt at w
    apply w.right.right.left.enlarge _ le_rfl
    have a := orderedRank (up x) .here (up p)
    have b : formulaRank (ScopeCalculus.edge (.fvar (up g)) (nm (up x)) (nm .here)) = 0 := rfl
    simp only [formulaRank,guardRank,b]
    omega
  unfold candidate at h
  apply (h.exE (q:=guard (nm p)) s).enlarge _ (by decide)
  have a := rowRank (up g) (up x) .here (up p)
  rw [guardRank]
  omega

theorem markGuard (h : Deduction Γ (selectPair g a p) 512 8) :
    Deduction Γ (guard (nm p)) 512 12 := by
  let q := (lit .here (up a)).conj (candidate (up g) .here (up p))
  have w : Deduction (q :: liftHyps .raw Γ) q 0 0 := .hyp .here
  have r := candidateRank (up g) .here (up p)
  have s := candidateGuard (g:=up g) (x:=.here) (p:=up p)
    (w.right.enlarge (by simp only [formulaRank,litRank]; omega) le_rfl)
  unfold selectPair at h
  apply (h.exE (q:=guard (nm p)) s).enlarge _ le_rfl
  simp only [formulaRank,litRank,guardRank]
  omega

theorem guardOwner {Ξ : Assumptions (.raw :: F)} {a : Idx (.raw :: F)} {l c g : C (.raw :: F)}
    (h : Ref Ξ (packet a l c .here)) (i : Ref Ξ (marks g a l)) :
    Deduction Ξ (guard top) 512 36 := by
  let m := lit .here (up (.here : Idx (.raw :: F)))
  have u := markGuard (readMark (.there (q:=m) (raisePacket h))
    (.there (raiseMarks i)) (p:=.here) .here)
  have v : Deduction Ξ (Local.RankStep.guardedChildren F) 512 14 := by
    apply u.intro.allI.enlarge _ le_rfl
    simp only [m,formulaRank,litRank,guardRank]
    decide
  have d : Deduction (Local.RankStep.guardedChildren F :: Ξ) (guard top) 100 33 :=
    Local.RankStep.guardI ((Deduction.hyp .here).enlarge (by decide) (by decide))
  apply (v.cut d).enlarge _ (by decide)
  exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.GraphCollect
end
