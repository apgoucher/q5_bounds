import Q5Bounds.Q5.Lower.Frontend.CodeQuotDiagEdge

/-! # Matching the two sides of a diagonal edge -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open Graph
open private sym from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

namespace Diagonal
variable {c : C F} {x y : R F}

private theorem matchRight {u y : R F}
    (l : Deduction Γ (lit u y) 16 8) (r : Deduction Γ (edge c u u) 6000 1611) :
    Deduction Γ (rightMatch c u y) 6000 1620 := by
  let b := (lit .here (up y)).conj (edge (up c) (up u) .here)
  have w := l.andI r
  apply (Deduction.exIBound b.abstractFreeTop (nm u) w).enlarge
  · simp only [b,formulaRank_abstract,formulaRank,litRank,edgeRank]
    decide
  · decide

private theorem matchLeft {u x : R F}
    (l : Deduction Γ (lit u x) 16 8) (r : Deduction Γ (edge c u u) 6000 1611) :
    Deduction Γ (leftMatch c x u) 6000 1620 := by
  let b := (lit .here (up x)).conj (edge (up c) .here (up u))
  have w := l.andI r
  apply (Deduction.exIBound b.abstractFreeTop (nm u) w).enlarge
  · simp only [b,formulaRank_abstract,formulaRank,litRank,edgeRank]
    decide
  · decide

private theorem move {u : R F} (e : Deduction Γ (same x y) 8 5)
    (h : Deduction Γ (lit u x) 0 0) : Deduction Γ (lit u y) 16 8 :=
  (e.eqSubstBound (.rel .member (.cons (.fvar u) (.cons (.bvar .here) .nil))) h).enlarge
    (of_decide_eq_true rfl) (by decide)

private abbrev pairs (Γ : Assumptions F) (n : Nat) :=
  Deduction Γ (.fromSentence RawRelationCodes.unorderedPairs) 5961 n

private theorem liftPairs (s : Kind) (p : pairs Γ d) : pairs (liftHyps s Γ) (d+1) := by
  cases F <;> exact p.lift s

private theorem directions (h : Ref Γ (law c)) (p : pairs Γ 155)
    (e : Deduction Γ (same x y) 0 0) :
    Deduction Γ ((forth c x y).conj (back c x y)) 6000 1640 := by
  have p' := pairAll_cost (liftPairs .raw p)
  have r := selfEdge .here (raise h) (p'.enlarge le_rfl (by decide))
  have t : Deduction (liftHyps .raw Γ) (same (up x) (up y)) 0 1 := e.lift .raw
  have f : Deduction Γ (forth c x y) 6000 1630 := by
    let q := lit .here (up x)
    have a := move (u := .here) ((t.weaken q).enlarge (by decide) (by decide)) (.hyp .here)
    apply (matchRight a (r.weaken q)).intro.allI.enlarge
    · simp only [q,rightMatch,formulaRank,formulaRank_ex,edgeRank,litRank]
      decide
    · decide
  have b : Deduction Γ (back c x y) 6000 1630 := by
    let q := lit .here (up y)
    have a := move (u := .here) ((sym (t.weaken q)).enlarge (by decide) (by decide)) (.hyp .here)
    apply (matchLeft a (r.weaken q)).intro.allI.enlarge
    · simp only [q,leftMatch,formulaRank,formulaRank_ex,edgeRank,litRank]
      decide
    · decide
  apply (f.andI b).enlarge
  · simp only [formulaRank,forthRank,backRank]
    decide
  · decide

private theorem stepProof (x y : R F) (h : Ref Γ (law c)) (p : pairs Γ 153) :
    Deduction Γ (Graph.step c x y) 6000 1660 := by
  let q := edge c x y
  let Δ := q :: Γ
  have l : Deduction Δ q 0 0 := .hyp .here
  have e := (collapse x y (.there (q := q) h)).mp l
  have w := directions (x := x) (y := y) (.there (.there h))
    ((p.weaken q).weaken (same x y)) (.hyp .here)
  apply (e.cut w).intro.enlarge
  · simp only [q,formulaRank,edgeRank,forthRank,backRank]
    decide
  · decide

private theorem certificate (x : R F) (h : Ref Γ (law c)) (p : pairs Γ 151) :
    Deduction Γ (packet c x x) 16000 1700 := by
  have p' := liftPairs .raw (liftPairs .raw p)
  have a : Deduction Γ (sound c) 6000 1670 := by
    have s := stepProof (up .here) .here (raise (raise h)) p'
    apply s.allI.allI.enlarge
    · simp only [formulaRank_all,stepRank]
      decide
    · decide
  have k := pairAll_cost (p.enlarge le_rfl (by decide))
  have b := selfEdge x h (k.enlarge le_rfl (by decide))
  apply (a.andI b).enlarge
  · simp only [formulaRank,soundRank,edgeRank]
    decide
  · decide

theorem reflexive (x : R F) (small : F.length ≤ 100) (short : Γ.length ≤ 100)
    (p : Deduction Γ (.fromSentence RawRelationCodes.unorderedPairs) 5961 149) :
    Deduction Γ (ep x x) 16000 14000 := by
  let Δ := classLaw (predicate F) :: liftHyps .cls Γ
  have lawHere : Ref Δ (law .here) := .here
  have w := certificate (.there x) lawHere ((liftPairs .cls p).weaken _)
  have t : formulaRank (predicate F) ≤ 1000 := (predicateRank _).le.trans (by decide)
  exact (byClass (x:=x) (y:=x) (predicate F) small short t w).enlarge le_rfl (by decide)

end Diagonal

namespace Input
open Source.Forcing.Realize.Critical

theorem diagonal : Deduction (liftHyps .raw (inside context)) (ep .here .here) 16000 14000 := by
  refine Diagonal.reflexive (Γ := liftHyps .raw (inside context)) .here (by decide) (by decide) ?_
  have p : Deduction (liftHyps .raw (inside context))
      (.fromSentence RawRelationCodes.unorderedPairs) 5961 117 := pairsInside.lift .raw
  exact p.enlarge le_rfl (by decide)

end Input
end Q5Bounds.Frontend.CodeInduction.Quot
end
