import Q5Bounds.Q5.Lower.Frontend.ForcingGraphCollectTotal

/-! # A single guarded domain and its restricted graph

The first existential fixes the domain A. The second fixes E, using the
same key throughout. Its literal members are all certified edges and
every literal member of A has an edge in E. This is the raw part of the
graph construction, before descent to quotient membership. -/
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

open RawCollect (guardRank)
open Uniform (inputScope)
open Local.GraphDomain (packet scope domainWithEdges)

def coverage (g : C F) (a b : Idx F) : Form F :=
  ((lit .here (up a)).imp (inside (up g) .here (up b))).forallFreeTop Kind.raw

def roster (g : C F) (a : Idx F) : Form (.raw :: F) :=
  (guard top).conj ((safe (up g) (up a) .here).conj (coverage (up g) (up a) .here))

def collection (g : C F) (a : Idx F) : Form F :=
  (roster g a).existsFreeTop Kind.raw

theorem coverageRank (g : C F) (a b : Idx F) : formulaRank (coverage g a b) ≤ 160 := by
  have h := insideRank (up g) .here (up b)
  simp only [coverage,formulaRank_all,formulaRank,litRank]
  omega

theorem rosterRank (g : C F) (a : Idx F) : formulaRank (roster g a) ≤ 160 := by
  rw [roster,formulaRank,guardRank,formulaRank]
  exact max_le (by decide) (max_le (safeRank ..) (coverageRank ..))

theorem collectionRank (g : C F) (a : Idx F) : formulaRank (collection g a) ≤ 160 := by
  rw [collection,formulaRank_ex]
  exact max_le (by decide) (rosterRank ..)

private theorem applyToAll {m p q : Form (.raw :: F)}
    (r : formulaRank m = 0) (s : formulaRank p ≤ 378) (t : formulaRank q ≤ 150)
    (h : Deduction Γ ((m.imp (p.imp q)).forallFreeTop Kind.raw) 6000 10)
    (j : Deduction Γ ((m.imp p).forallFreeTop Kind.raw) 6000 840) :
    Deduction Γ ((m.imp q).forallFreeTop Kind.raw) 6000 848 := by
  have i : Deduction (m :: liftHyps .raw Γ) m 0 0 := .hyp .here
  have u := ((Local.Owner.opened h).weaken m).mp i
  have v := ((Local.Owner.opened j).weaken m).mp i
  apply (u.mp v).intro.allI.enlarge _ (by decide)
  simp only [formulaRank,r,max_le_iff]
  repeat' apply And.intro
  all_goals omega

theorem cover (h : Deduction Γ (complete g a b) 6000 10)
    (j : Deduction Γ (ready g a) 6000 840) : Deduction Γ (coverage g a b) 6000 848 := by
  exact applyToAll (litRank ..) (foundRank ..) (insideRank ..) h j

private theorem repack {p q r t : Form F}
    (kp : formulaRank p ≤ 384) (kq : formulaRank q ≤ 384)
    (kr : formulaRank r ≤ 384) (kt : formulaRank t ≤ 384)
    (w : Deduction Γ (p.conj (q.conj r)) 0 0) (z : Deduction Γ t 6000 848) :
    Deduction Γ (p.conj (q.conj t)) 6000 850 := by
  apply (w.left.andI (w.right.left.andI z)).enlarge _ le_rfl
  simp only [formulaRank,max_le_iff]
  repeat' apply And.intro
  all_goals omega

private theorem projectRoster {p q r : Form F}
    (a : formulaRank p ≤ 384) (b : formulaRank q ≤ 384) (c : formulaRank r ≤ 384)
    (w : Deduction Γ (p.conj (q.conj r)) 0 0) : Deduction Γ r 6000 10 := by
  apply w.right.right.enlarge _ (by decide)
  simp only [formulaRank]; omega

private theorem realizeRoster (h : Deduction Γ (ready g a) 6000 837) :
    Deduction (claim g a :: liftHyps .raw Γ) (roster g a) 6000 850 := by
  let Δ := claim g a :: liftHyps .raw Γ
  have j := (h.lift .raw).weaken (claim g a)
  rw [Compose.weaken,rReady] at j
  have w : Deduction Δ (claim g a) 0 0 := .hyp .here
  unfold claim at w
  have t := safeRank (up g) (up a) .here
  have s := completeRank (up g) (up a) .here
  have v := coverageRank (up g) (up a) .here
  have p : Deduction Δ (complete (up g) (up a) .here) 6000 10 :=
    projectRoster (by rw [guardRank]; decide) (t.trans (by decide)) s w
  have z := cover p (j.enlarge le_rfl (by decide))
  exact repack (by rw [guardRank]; decide) (t.trans (by decide)) s (v.trans (by decide)) w z

theorem realizeCollection (h : Deduction Γ (ready g a) 6000 837)
    (i : Deduction Γ (promise g a) 6000 1628) :
    Deduction Γ (collection g a) 6000 1629 := by
  obtain ⟨u,ur,uh⟩ := realizeRoster h
  unfold promise at i
  unfold collection
  obtain ⟨z,zr,zh⟩ := i
  refine ⟨z.exE u.exIHere,?_,?_⟩
  · erw [rank_exE,rank_exIHere]
    have p := claimRank g a
    have q := rosterRank g a
    simp only [sortRank,formulaRank_ex]
    omega
  · erw [height_exE,height_exIHere]; omega

theorem edges : Deduction scope (collection classKey .here) 6000 1629 :=
  realizeCollection domainReady
    (collect setupInputs (by decide) (by decide +kernel) (by decide +kernel) classKey .here)

abbrev bothSets : Form (.raw :: inputScope) :=
  packet.conj (collection classKey .here)

private theorem pairEx {A B : Form (.raw :: F)} (s : formulaRank A ≤ 100)
    (t : formulaRank B ≤ 160)
    (u : Deduction Γ (A.existsFreeTop Kind.raw) 5961 161)
    (v : Deduction (A :: liftHyps .raw Γ) B 6000 1629) :
    Deduction Γ ((A.conj B).existsFreeTop Kind.raw) 6000 1635 := by
  have w : Deduction (A :: liftHyps .raw Γ) A 0 0 := .hyp .here
  have j : Deduction (A :: liftHyps .raw Γ) (A.conj B) 6000 1630 := by
    apply (w.andI v).enlarge _ le_rfl
    simp only [formulaRank]
    omega
  obtain ⟨x,ur,uh⟩ := u
  obtain ⟨y,vr,vh⟩ := j
  refine ⟨x.exE y.exIHere,?_,?_⟩
  · erw [rank_exE,rank_exIHere,formulaRank_ex]
    simp only [formulaRank,sortRank]
    omega
  · erw [height_exE,height_exIHere]; omega

theorem paired : Deduction context (bothSets.existsFreeTop Kind.raw) 6000 1635 :=
  pairEx (A:=packet) (by decide +kernel) (collectionRank ..) domainWithEdges edges

theorem atSetup : Deduction ForcedFinish.start
    (Telescope.lift (bothSets.existsFreeTop Kind.raw) [.num,.num]) 6000 1645 :=
  Local.Vacant.inSetup paired

end Q5Bounds.Frontend.SetProof.GraphCollect
end
