import Q5Bounds.Q5.Lower.Frontend.CodeUnionRegistration

/-! # The registered relation gives bounded literal witnesses -/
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

open private fwd raiseRef from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

def marks (l : C F) : Form F :=
  ((belongs top (.fvar (up l))).iff (guard top)).forallFreeTop Kind.raw

def raisePacket (h : Ref Γ (packet a l c b)) :
    Ref (liftHyps .raw Γ) (packet (up a) (up l) (up c) (up b)) := by
  have t := raiseRef h
  rw [Compose.weaken,rPacket] at t
  exact t

theorem getMark (h : Ref Γ (marks l)) (x : Idx F) :
    Deduction Γ ((belongs (nm x) (.fvar l)).iff (guard (nm x))) 100 1 := by
  have t := Deduction.hyp h
  unfold marks at t
  apply (t.allE (nm x)).enlarge _ le_rfl
  exact of_decide_eq_true rfl

theorem oneRank (c : C F) (b : Idx F) : formulaRank (one c b) = 12 := by
  simp only [one,sequent,choice,low,formulaRank_all,formulaRank_ex,formulaRank,edgeRank]
  rfl

theorem membersRank (l : C F) (b : Idx F) : formulaRank (members l b) = 5 := rfl

theorem memberAt (h : Ref Γ (packet a l c b)) (x : Idx F) :
    Deduction Γ (unary l x b) 100 3 := by
  have t : Deduction Γ (packet a l c b) 0 0 := .hyp h
  unfold packet at t
  have j := t.right.left
  unfold members at j
  apply (j.allE (nm x)).enlarge _ le_rfl
  simp only [formulaRank,oneRank]
  exact of_decide_eq_true rfl

theorem lowerRank (a b : Idx F) : formulaRank (lower a b) = 0 := rfl

theorem guardOwner {Ξ : Assumptions (.raw :: F)} {a : Idx (.raw :: F)} {l c : C (.raw :: F)}
    (h : Ref Ξ (packet a l c .here)) (i : Ref Ξ (marks l)) :
    Deduction Ξ (guard top) 100 33 := by
  apply Local.RankStep.guardI
  let q := lit .here (up (.here : Idx (.raw :: F)))
  let Δ := q :: liftHyps .raw Ξ
  have u : Ref Δ (marks (up l)) := .there (raiseRef i)
  have r := memberAt (.there (q:=q) (raisePacket h)) .here
  have t := (fwd (getMark u .here)).mp ((fwd r).mp (Deduction.hyp .here)).right
  apply t.intro.allI.enlarge _ (by decide)
  simp only [q,formulaRank,lowerRank,Graph.litRank,rank_belongs,guardRank]
  decide

theorem putLow (h : Ref Γ (packet a l c b)) (i : Ref Γ (marks l))
    (r : Deduction Γ (lower x b) 100 1)
    (g : Deduction Γ (guard (nm x)) 512 18) :
    Deduction Γ (lit x b) 512 24 := by
  have u := (getMark i x).backward.mp g
  apply ((memberAt h x).backward.mp (r.andI u)).enlarge _ (by decide)
  simp only [formulaRank,lowerRank,Graph.litRank,rank_belongs,guardRank]
  decide

theorem sequentAt (h : Ref Γ (packet a l c b)) (x : Idx F) :
    Deduction Γ (sequent c x b) 100 3 := by
  have t : Deduction Γ (packet a l c b) 0 0 := .hyp h
  unfold packet at t
  have g : Deduction Γ (one c b) 100 2 := by
    apply t.right.right.enlarge _ le_rfl
    simp only [formulaRank,membersRank,oneRank,lowerRank]
    decide
  unfold one at g
  have k := g.allE (nm x)
  rw [atRaw,rSequent] at k
  apply k.enlarge _ le_rfl
  simp only [formulaRank,sequent,choice,formulaRank_ex,low,edgeRank,lowerRank,sortRank]
  decide

private theorem belowAt (h : Ref Γ (packet a l c b)) (o : RawUnion.OrderTests Γ 130)
    (m : Ref Γ (lit x a)) : Deduction Γ (lower x b) 6000 136 := by
  have y : Deduction Γ ((lit x a).imp (lower x a)) 5961 132 := by
    apply ((o.down.allEBound (nm a)).allEBound (nm x)).enlarge <;> exact of_decide_eq_true rfl
  have v : Deduction Γ ((lower x a).imp ((lower a b).imp (lower x b))) 5961 133 := by
    apply (((o.trans.allEBound (nm b)).allEBound (nm a)).allEBound (nm x)).enlarge
      <;> exact of_decide_eq_true rfl
  have g := Deduction.hyp h
  unfold packet at g
  apply ((v.mp (y.mp (Deduction.hyp m))).mp g.left).enlarge _ (by decide)
  simp only [formulaRank,membersRank,oneRank]
  exact of_decide_eq_true rfl

private theorem smallEdge (p : depth P ≤ 90) (f : Ref Γ (packet a l c b))
    (h : Ref Γ (law P σ c)) (o : RawUnion.OrderTests Γ 130) (w : Merge.pairs Γ 153)
    (m : Ref Γ (lit x a)) (r : Ref Γ (found P σ x)) :
    Deduction Γ (low c x b) 6000 1607 := by
  have y := (belowAt f o m).andI (someEdge p h w (Deduction.hyp r))
  apply ((sequentAt f x).mp y).enlarge _ (by decide)
  simp only [formulaRank,choice,formulaRank_ex,edgeRank]
  exact of_decide_eq_true rfl

theorem finishLow (p : depth P ≤ 90) (f : Ref Γ (packet a l c b))
    (i : Ref Γ (marks l)) (h : Ref Γ (law P σ c))
    (r : Deduction Γ (low c x b) 6000 1607) :
    Deduction Γ (inside P σ x b) 6000 1608 := by
  let q := (lower .here (up b)).conj (Graph.edge (up c) (up x) .here)
  let Δ := q :: liftHyps .raw Γ
  have j : Ref Δ (law P (up ∘ σ) (up c)) := .there (raise h)
  have u : Ref Δ (marks (up l)) := .there (raiseRef i)
  have w : Deduction Δ q 0 0 := .hyp .here
  have g : Deduction Δ (relation P (up ∘ σ) (up x) .here) 512 17 := by
    apply ((collapse p j (up x) .here).mp w.right).enlarge _ le_rfl
    simp only [formulaRank,lowerRank,edgeRank]
    decide
  have z : Deduction Δ (guard top) 512 18 := by
    apply g.left.enlarge _ le_rfl
    have k := readRank p (up ∘ σ) (up x) .here
    simp only [formulaRank,guardRank]; omega
  have l := putLow (.there (q:=q) (raisePacket f)) u
    (w.left.enlarge (by simp only [formulaRank,lowerRank,edgeRank]; decide) le_rfl) z
  have t : Deduction Δ ((lit .here (up b)).conj (relation P (up ∘ σ) (up x) .here)) 512 26 := by
    apply (l.andI g).enlarge _ le_rfl
    have k := relRank p (up ∘ σ) (up x) .here
    simp only [formulaRank,Graph.litRank]; omega
  obtain ⟨e,er,eh⟩ := t
  have s : Deduction Δ ((inside P σ x b).weakenFree Kind.raw) 512 27 := by
    refine ⟨e.exIHere,?_,?_⟩
    · erw [rank_exIHere]
      have k := relRank p (up ∘ σ) (up x) .here
      simp only [formulaRank,Graph.litRank,sortRank]; omega
    · erw [height_exIHere]; omega
  unfold low at r
  apply (r.exE (q:=inside P σ x b) s).enlarge _ (by decide)
  have r := insideRank p σ x b
  simp only [formulaRank,lowerRank,edgeRank]; omega

def propertyAt (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (x a b : Idx F) :=
  (lit x a).imp ((found P σ x).imp (inside P σ x b))

def owner (P : HF.Formula (n+2)) (σ : Fin n → Idx F) (a b : Idx F) : Form F :=
  (propertyAt P (up ∘ σ) .here (up a) (up b)).forallFreeTop Kind.raw

theorem propRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (x a b : Idx F) :
    formulaRank (propertyAt P σ x a b) ≤ 382 := by
  have u := foundRank p σ x
  have v := insideRank p σ x b
  simp only [propertyAt,formulaRank,Graph.litRank]; omega

theorem ownerRank (p : depth P ≤ 90) (σ : Fin n → Idx F) (a b : Idx F) :
    formulaRank (owner P σ a b) ≤ 384 := by
  rw [owner,formulaRank_all]
  exact Nat.add_le_add_right (propRank p ..) 2

theorem boundAt (p : depth P ≤ 90) (f : Ref Γ (packet a l c b))
    (i : Ref Γ (marks l)) (h : Ref Γ (law P σ c)) (o : RawUnion.OrderTests Γ 127)
    (w : Merge.pairs Γ 150) : Deduction Γ (owner P σ a b) 6000 1611 := by
  let m := lit .here (up a)
  let r := found P (up ∘ σ) .here
  let Δ := r :: m :: liftHyps .raw Γ
  have u : Ref Δ (law P (up ∘ σ) (up c)) := .there (.there (raise h))
  have v : Ref Δ (marks (up l)) := .there (.there (raiseRef i))
  have j : Ref Δ (packet (up a) (up l) (up c) (up b)) := .there (.there (raisePacket f))
  have t := smallEdge p j u ((o.lift.weaken m).weaken r)
    (((Merge.liftPairs .raw w).weaken m).weaken r) (x:=.here) (.there .here) .here
  have q := finishLow p j v u t
  apply q.intro.intro.allI.enlarge _ le_rfl
  have k := foundRank p (up ∘ σ) .here
  have s := insideRank p (up ∘ σ) .here (up b)
  simp only [m,r,formulaRank,Graph.litRank]; omega

end Q5Bounds.Frontend.SetProof.RawCollect
end
