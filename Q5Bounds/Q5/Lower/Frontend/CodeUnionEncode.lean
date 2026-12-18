import Q5Bounds.Q5.Lower.Frontend.CodeUnionRelation

/-! # Coding a guarded witness by an ordered pair -/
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

open Graph (codeAt codeFor uniqueAt)
open Merge (pairs)

private theorem subst {q : Form (.raw :: F)} (e : Deduction Γ (Diagonal.same a b) 1100 1040)
    (h : Deduction Γ (q.instantiateFreeTop (nm a)) 1100 d) (r : formulaRank q ≤ 378) :
    Deduction Γ (q.instantiateFreeTop (nm b)) 1100 (max d 1041 + 1) := by
  obtain ⟨u,ur,uh⟩ := e
  obtain ⟨w,wr,wh⟩ := h
  refine ⟨u.eqSubst q w,?_,?_⟩
  · rw [rank_eqSubst]; omega
  · rw [height_eqSubst]; omega

private theorem transport (p : depth P ≤ 90) (h : Deduction Γ (relation P σ a b) 512 8)
    (ha : Deduction Γ (Diagonal.same a u) 1100 1040)
    (hb : Deduction Γ (Diagonal.same b v) 1100 1040) :
    Deduction Γ (relation P σ u v) 1100 1050 := by
  let q := relation P (up ∘ σ) .here (up b)
  have g : Deduction Γ (q.instantiateFreeTop (nm a)) 1100 8 := by
    rw [atRaw,rRel]; exact h.enlarge (by decide) le_rfl
  have t := subst (q:=q) ha g (relRank p ..)
  rw [atRaw,rRel] at t
  let r := relation P (up ∘ σ) (up u) .here
  have s : Deduction Γ (r.instantiateFreeTop (nm b)) 1100 1042 := by
    rw [atRaw,rRel]; exact t
  have k := subst (q:=r) hb s (relRank p ..)
  rw [atRaw,rRel] at k
  exact k.enlarge le_rfl (by decide)

private theorem unique (p : depth P ≤ 90) (u v : Idx F)
    (w : Deduction Γ (coord (nm a) (nm b) (nm z)) 16 6)
    (h : Deduction Γ (relation P σ a b) 512 7) :
    Deduction Γ (readCode P σ z u v) 1100 1051 := by
  let q := coord (nm u) (nm v) (nm z)
  let Δ := q :: Γ
  have i : Deduction Δ q 0 0 := .hyp .here
  have d := (uniqueAt (Γ:=Δ) a b u v z |>.mp (w.weaken _)).mp i
  have l : Deduction Δ (Diagonal.same a u) 1100 1040 := by
    apply d.left.enlarge <;> exact of_decide_eq_true rfl
  have r : Deduction Δ (Diagonal.same b v) 1100 1040 := by
    apply d.right.enlarge <;> exact of_decide_eq_true rfl
  apply (transport p (h.weaken _) l r).intro.enlarge _ le_rfl
  exact max_le le_rfl ((codeRank p ..).trans (by decide))

private theorem build (p : depth P ≤ 90) (w : Deduction Γ (coord (nm a) (nm b) (nm z)) 0 0)
    (h : Deduction Γ (relation P σ a b) 512 4) :
    Deduction Γ (block P σ z) 1100 1053 := by
  let Δ := liftHyps .raw (liftHyps .raw Γ)
  have t : Deduction Δ (coord (nm (up (up a))) (nm (up (up b))) (nm (up (up z)))) 0 2 :=
    (w.lift .raw).lift .raw
  have l : Deduction Δ (relation P (up ∘ up ∘ σ) (up (up a)) (up (up b))) 512 6 := by
    have w := (h.lift .raw).lift .raw
    simp only [Compose.weaken,rRel] at w
    exact w
  have r := unique p (up .here) .here (t.enlarge (by decide) (by decide))
    (l.enlarge le_rfl (by decide))
  apply r.allI.allI.enlarge _ le_rfl
  rw [formulaRank_all]
  have h := codeRank p (up ∘ up ∘ σ) (up (up z)) (up .here) .here
  omega

private theorem onCode (p : depth P ≤ 90) (h : Ref Γ (law P σ c))
    (r : Ref Γ (relation P σ a b)) :
    Deduction (coord (nm (up a)) (nm (up b)) top :: liftHyps .raw Γ)
      ((Graph.edge c a b).weakenFree Kind.raw) 1200 1064 := by
  let q := coord (nm (up a)) (nm (up b)) top
  let Δ := q :: liftHyps .raw Γ
  have w : Deduction Δ q 0 0 := .hyp .here
  have l : Deduction Δ (relation P (up ∘ σ) (up a) (up b)) 512 4 := by
    have t := (Deduction.hyp r).lift .raw
    rw [Compose.weaken,rRel] at t
    exact (t.weaken q).enlarge (by decide) (by decide)
  have e := build p w l
  have t : Deduction Δ (coded c a b) 1200 1060 := by
    apply (w.andI ((readLaw p h q).backward.mp e)).enlarge
    · have j : formulaRank (predicate P σ) ≤ 384 := blockRank p _ _
      simp only [q,formulaRank,rank_belongs,rank_coord]; omega
    · decide
  obtain ⟨g,gr,gh⟩ := t
  refine ⟨g.exIHere,?_,?_⟩
  · erw [rank_exIHere,codedRank]; exact max_le gr (by decide)
  · erw [height_exIHere]; omega

theorem install (p : depth P ≤ 90) (h : Ref Γ (law P σ c)) (w : pairs Γ 155)
    (r : Ref Γ (relation P σ a b)) :
    Deduction Γ (Graph.edge c a b) 6000 1600 := by
  have q := codeAt a b (pairAll_cost (w.enlarge le_rfl (by decide)))
  unfold codeFor at q
  apply (q.exE (q:=Graph.edge c a b) (onCode p h r)).enlarge
  · simp only [edgeRank,rank_coord]; decide
  · decide

def found (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (x : Idx F) : Form F :=
  (relation P (up ∘ σ) (up x) .here).existsFreeTop Kind.raw

def inside (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (x b : Idx F) : Form F :=
  (lit .here (up b)).conj (relation P (up ∘ σ) (up x) .here) |>.existsFreeTop Kind.raw

def choice (c : C F) (x : Idx F) : Form F :=
  (Graph.edge (up c) (up x) .here).existsFreeTop Kind.raw

def low (c : C F) (x b : Idx F) : Form F :=
  ((lower .here (up b)).conj (Graph.edge (up c) (up x) .here)).existsFreeTop Kind.raw

theorem foundRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (x : Idx F) :
    formulaRank (found P σ x) ≤ 378 := by
  rw [found,formulaRank_ex]
  exact max_le (by decide) (relRank p ..)

theorem insideRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (x b : Idx F) :
    formulaRank (inside P σ x b) ≤ 378 := by
  rw [inside,formulaRank_ex,formulaRank]
  exact max_le (by decide) (max_le (Nat.zero_le _) (relRank p ..))

theorem someEdge (p : depth P ≤ 90) (h : Ref Γ (law P σ c)) (w : pairs Γ 153)
    (r : Deduction Γ (found P σ x) 0 0) :
    Deduction Γ (choice c x) 6000 1605 := by
  let l := relation P (up ∘ σ) (up x) .here
  let Δ := l :: liftHyps .raw Γ
  have i : Ref Δ (law P (up ∘ σ) (up c)) := .there (raise h)
  have t := install p i ((Merge.liftPairs .raw w).weaken l)
    (show Ref Δ (relation P (up ∘ σ) (up x) .here) from .here)
  obtain ⟨u,ur,uh⟩ := t
  have s : Deduction Δ ((choice c x).weakenFree Kind.raw) 6000 1601 := by
    refine ⟨u.exIHere,?_,?_⟩
    · erw [rank_exIHere,edgeRank]; exact max_le ur (by decide)
    · erw [height_exIHere]; omega
  unfold found at r
  apply (r.exE (q:=choice c x) s).enlarge _ le_rfl
  have t := relRank p (up ∘ σ) (up x) .here
  simp only [choice,formulaRank_ex,edgeRank,sortRank]; omega

end Q5Bounds.Frontend.SetProof.RawCollect
end
