import Q5Bounds.Q5.Lower.Frontend.ForcingGraphRelation

/-! # Installing a candidate as an edge of the relation class

Pair the candidate coordinates and compare any other decomposition
of that pair with the given coordinates. Equality substitution in the
two raw places transports the candidate while fixing the class key.
The defining class law then gives membership of the code. This proves
the converse of collapse and carries the existential witness through
to the choice premise of literal Collection. -/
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

open Graph (codeAt codeFor uniqueAt)
open Merge (pairs)
open private RawCollect.subst from Q5Bounds.Q5.Lower.Frontend.CodeUnionEncode
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

private theorem transport (h : Deduction Γ (candidate g a b) 512 8)
    (ha : Deduction Γ (Diagonal.same a u) 1100 1040)
    (hb : Deduction Γ (Diagonal.same b v) 1100 1040) :
    Deduction Γ (candidate g u v) 1100 1050 := by
  let q := candidate (up g) .here (up b)
  have premise : Deduction Γ (q.instantiateFreeTop (nm a)) 1100 8 := by
    rw [atRaw,rCandidate]; exact h.enlarge (by decide) le_rfl
  have t := RawCollect.subst (q:=q) ha premise ((candidateRank ..).trans (by decide))
  rw [atRaw,rCandidate] at t
  let r := candidate (up g) (up u) .here
  have s : Deduction Γ (r.instantiateFreeTop (nm b)) 1100 1042 := by
    rw [atRaw,rCandidate]; exact t
  have k := RawCollect.subst (q:=r) hb s ((candidateRank ..).trans (by decide))
  rw [atRaw,rCandidate] at k
  exact k.enlarge le_rfl (by decide)

private theorem unique (u v : Idx F)
    (w : Deduction Γ (coord (nm a) (nm b) (nm z)) 16 6)
    (h : Deduction Γ (candidate g a b) 512 7) :
    Deduction Γ (readCode g z u v) 1100 1051 := by
  let q := coord (nm u) (nm v) (nm z)
  let Δ := q :: Γ
  have i : Deduction Δ q 0 0 := .hyp .here
  have d := (uniqueAt (Γ:=Δ) a b u v z |>.mp (w.weaken _)).mp i
  have l : Deduction Δ (Diagonal.same a u) 1100 1040 := by
    apply d.left.enlarge <;> exact of_decide_eq_true rfl
  have r : Deduction Δ (Diagonal.same b v) 1100 1040 := by
    apply d.right.enlarge <;> exact of_decide_eq_true rfl
  apply (transport (h.weaken _) l r).intro.enlarge _ le_rfl
  exact max_le le_rfl ((codeRank ..).trans (by decide))

private theorem build (w : Deduction Γ (coord (nm a) (nm b) (nm z)) 0 0)
    (h : Deduction Γ (candidate g a b) 512 4) :
    Deduction Γ (block g z) 1100 1053 := by
  let Δ := liftHyps .raw (liftHyps .raw Γ)
  have t : Deduction Δ (coord (nm (up (up a))) (nm (up (up b))) (nm (up (up z)))) 0 2 :=
    (w.lift .raw).lift .raw
  have l : Deduction Δ (candidate (up (up g)) (up (up a)) (up (up b))) 512 6 := by
    have w := (h.lift .raw).lift .raw
    simp only [Compose.weaken,rCandidate] at w
    exact w
  have r := unique (up .here) .here (t.enlarge (by decide) (by decide))
    (l.enlarge le_rfl (by decide))
  apply r.allI.allI.enlarge _ le_rfl
  rw [formulaRank_all]
  have h := codeRank (up (up g)) (up (up z)) (up .here) .here
  omega

private theorem onCode (h : Ref Γ (law g c))
    (r : Ref Γ (candidate g a b)) :
    Deduction (coord (nm (up a)) (nm (up b)) top :: liftHyps .raw Γ)
      ((Graph.edge c a b).weakenFree Kind.raw) 1200 1064 := by
  let q := coord (nm (up a)) (nm (up b)) top
  let Δ := q :: liftHyps .raw Γ
  have w : Deduction Δ q 0 0 := .hyp .here
  have l : Deduction Δ (candidate (up g) (up a) (up b)) 512 4 := by
    have t := (Deduction.hyp r).lift .raw
    rw [Compose.weaken,rCandidate] at t
    exact (t.weaken q).enlarge (by decide) (by decide)
  have e := build w l
  have t : Deduction Δ (coded c a b) 1200 1060 := by
    apply (w.andI ((readLaw h q).backward.mp e)).enlarge
    · have j : formulaRank (predicate g) ≤ 384 := blockRank _ _
      simp only [q,formulaRank,rank_belongs,rank_coord]; omega
    · decide
  obtain ⟨proof,gr,gh⟩ := t
  refine ⟨proof.exIHere,?_,?_⟩
  · erw [rank_exIHere,codedRank]; exact max_le gr (by decide)
  · erw [height_exIHere]; omega

theorem install (h : Ref Γ (law g c)) (w : pairs Γ 155)
    (r : Ref Γ (candidate g a b)) :
    Deduction Γ (Graph.edge c a b) 6000 1600 := by
  have q := codeAt a b (pairAll_cost (w.enlarge le_rfl (by decide)))
  unfold codeFor at q
  apply (q.exE (q:=Graph.edge c a b) (onCode h r)).enlarge
  · simp only [edgeRank,rank_coord]; decide
  · decide

open private iffIntro from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

theorem edgeIff (h : Ref Γ (law g c)) (w : pairs Γ 154) (x y : Idx F) :
    Deduction Γ ((Graph.edge c x y).iff (candidate g x y)) 6000 1602 := by
  let q := candidate g x y
  have back := install (.there (q:=q) h) (w.weaken q)
    (show Ref (q :: Γ) (candidate g x y) from .here)
  apply (iffIntro (collapse h x y) back.intro).enlarge _ le_rfl
  have b := candidateRank g x y
  simp only [q,formulaRank,edgeRank]
  omega

def found (g : C F) (x : Idx F) : Form F :=
  (candidate (up g) (up x) .here).existsFreeTop Kind.raw

theorem foundRank (g : C F) (x : Idx F) :
    formulaRank (found g x) ≤ 378 := by
  rw [found,formulaRank_ex]
  exact max_le (by decide) ((candidateRank ..).trans (by decide))

theorem rFound (ρ : VariableRenaming F G) (g : C F) (x : Idx F) :
    (found g x).renameFree ρ = found (ρ g) (ρ x) := by
  rw [found,Q5Bounds.Frontend.Sets.rename_exists,rCandidate]
  rfl

theorem someEdge (h : Ref Γ (law g c)) (w : pairs Γ 153)
    (r : Deduction Γ (found g x) 0 0) :
    Deduction Γ (RawCollect.choice c x) 6000 1605 := by
  let l := candidate (up g) (up x) .here
  let Δ := l :: liftHyps .raw Γ
  have i : Ref Δ (law (up g) (up c)) := .there (raise h)
  have t := install i ((Merge.liftPairs .raw w).weaken l)
    (show Ref Δ (candidate (up g) (up x) .here) from .here)
  obtain ⟨u,ur,uh⟩ := t
  have s : Deduction Δ ((RawCollect.choice c x).weakenFree Kind.raw) 6000 1601 := by
    refine ⟨u.exIHere,?_,?_⟩
    · erw [rank_exIHere,edgeRank]; exact max_le ur (by decide)
    · erw [height_exIHere]; omega
  unfold found at r
  apply (r.exE (q:=RawCollect.choice c x) s).enlarge _ le_rfl
  have t := candidateRank (up g) (up x) .here
  simp only [RawCollect.choice,formulaRank_ex,edgeRank,sortRank]; omega

end Q5Bounds.Frontend.SetProof.GraphCollect
end
