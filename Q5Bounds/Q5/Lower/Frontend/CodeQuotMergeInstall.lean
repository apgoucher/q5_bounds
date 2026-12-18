import Q5Bounds.Q5.Lower.Frontend.CodeQuotMergeRoot

/-! # From matches of members to edges in the new class -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open Graph
namespace Merge
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}
variable {c l : C F} {x y u v a b z : R F}

open Source.Forcing.Realize.Critical.Local.Owner (opened)
open Compose (rightRank leftRank)

private theorem flip (h : Deduction Γ (either a b) 64 1) :
    Deduction Γ (either b a) 64 8 := by
  unfold either at h ⊢
  obtain ⟨p,r,t⟩ := h
  refine ⟨p.orE (Proof.orR (.hyp .here)) (Proof.orL (.hyp .here)),?_,?_⟩
  · simp only [orE,Proof.orR,Proof.orL,Proof.rank,formulaRank,readyRank]; omega
  · simp only [orE,Proof.orR,Proof.orL,height]; omega

private theorem insert (h : Ref Γ (law c x y)) (p : pairs Γ 155)
    (e : Deduction Γ (either a b) 64 8) : Deduction Γ (edge c a b) 6000 1600 := by
  apply install h p
  apply (orL e).enlarge
  · simp only [formulaRank,rootRank,eitherRank]; decide
  · decide

private theorem toRight (h : Ref Γ (law c x y)) (p : pairs Γ 153)
    (a : Deduction Γ (track u v) 64 8) :
    Deduction Γ (rightMatch c u v) 6000 1620 := by
  let q := witness (up u) (up v) .here
  let Δ := q :: liftHyps .raw Γ
  have w : Deduction Δ q 0 0 := .hyp .here
  unfold q witness at w
  have e : Deduction Δ (either (up u) .here) 64 1 := by
    apply w.right.enlarge _ le_rfl
    simp only [formulaRank,eitherRank,litRank]; decide
  have t := insert (.there (raise h)) ((liftPairs .raw p).weaken q)
    (e.enlarge le_rfl (by decide))
  have d : Deduction Δ ((rightMatch c u v).weakenFree Kind.raw) 6000 1610 := by
    obtain ⟨r,rk,rh⟩ := w.left.andI t
    refine ⟨r.exIHere,?_,?_⟩
    · erw [rank_exIHere]
      simp only [formulaRank,litRank,edgeRank,eitherRank,sortRank] at rk ⊢
      omega
    · erw [height_exIHere]; omega
  apply (a.exE (q:=rightMatch c u v) (b:=q) d).enlarge
  · simp only [q,witRank,rightRank]; decide
  · decide

private theorem toLeft (h : Ref Γ (law c x y)) (p : pairs Γ 153)
    (a : Deduction Γ (track u v) 64 8) :
    Deduction Γ (leftMatch c v u) 6000 1620 := by
  let q := witness (up u) (up v) .here
  let Δ := q :: liftHyps .raw Γ
  have w : Deduction Δ q 0 0 := .hyp .here
  unfold q witness at w
  have e : Deduction Δ (either (up u) .here) 64 1 := by
    apply w.right.enlarge _ le_rfl
    simp only [formulaRank,eitherRank,litRank]; decide
  have t := insert (.there (raise h)) ((liftPairs .raw p).weaken q)
    (flip e)
  have d : Deduction Δ ((leftMatch c v u).weakenFree Kind.raw) 6000 1610 := by
    obtain ⟨r,rk,rh⟩ := w.left.andI t
    refine ⟨r.exIHere,?_,?_⟩
    · erw [rank_exIHere]
      simp only [formulaRank,litRank,edgeRank,eitherRank,sortRank] at rk ⊢
      omega
    · erw [height_exIHere]; omega
  apply (a.exE (q:=leftMatch c v u) (b:=q) d).enlarge
  · simp only [q,witRank,leftRank]; decide
  · decide

private theorem child (a : Deduction Γ (flow u v) 64 1) :
    Deduction (lit .here (up u) :: liftHyps .raw Γ) (track .here (up v)) 64 8 := by
  unfold flow at a
  have r := opened a
  apply ((r.weaken (lit .here (up u))).mp (.hyp .here)).enlarge
  · simp only [formulaRank,litRank,trackRank]; decide
  · decide

theorem directions (h : Ref Γ (law c x y)) (p : pairs Γ 151) (i : Ref Γ (matchBoth a b)) :
    Deduction Γ ((forth c a b).conj (back c a b)) 6000 1630 := by
  have e : Deduction Γ (matchBoth a b) 0 0 := .hyp i
  have l : Deduction Γ (flow a b) 64 1 := by
    apply e.left.enlarge _ le_rfl
    simp only [formulaRank,flowRank]; decide
  have r : Deduction Γ (flow b a) 64 1 := by
    apply e.right.enlarge _ le_rfl
    simp only [formulaRank,flowRank]; decide
  have f := toRight (.there (raise h)) ((liftPairs .raw p).weaken _) (child l)
  have g := toLeft (.there (raise h)) ((liftPairs .raw p).weaken _) (child r)
  apply (f.intro.allI.andI g.intro.allI).enlarge
  · simp only [formulaRank,formulaRank_all,litRank,rightRank,leftRank]; decide
  · decide

end Merge
end Q5Bounds.Frontend.CodeInduction.Quot
end
