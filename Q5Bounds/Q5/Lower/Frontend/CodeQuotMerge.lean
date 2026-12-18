import Q5Bounds.Q5.Lower.Frontend.CodeQuotCompose
import Q5Bounds.Q5.Lower.Frontend.CodeQuotMergeInstall

/-! # Extensionality from two columns of matching witnesses

Extend the union of bisimulations and their converses by the pair of
parents. The two columns guarantee the matching property at this
additional pair. Every other edge carries its own certificate. -/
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

private theorem stepProof (a b : R F) (h : Ref Γ (law c x y))
    (p : pairs Γ 148) (m : Ref Γ (matchBoth x y)) :
    Deduction Γ (Graph.step c a b) 6000 1650 := by
  let q := edge c a b
  let r := link x y a b
  let w := matchBoth a b
  have i : Deduction (q :: Γ) q 0 0 := .hyp .here
  have l := (collapse (.there (q:=q) h) a b).mp i
  have k : Deduction (r :: q :: Γ) w 1100 1054 := fromLink (.there (.there m)) .here
  have d := directions (a:=a) (b:=b) (.there (.there (.there h)))
    (((p.weaken q).weaken r).weaken w) .here
  apply (l.cut (k.cut d)).intro.enlarge
  · simp only [q,w,formulaRank,bothRank,linkRank,forthRank,backRank,edgeRank]; decide
  · decide

private theorem certificate (h : Ref Γ (law c x y)) (p : pairs Γ 146)
    (m : Ref Γ (matchBoth x y)) :
    Deduction Γ (packet c x y) 16000 1700 := by
  have a : Deduction Γ (sound c) 6000 1660 := by
    have t := stepProof (up .here) .here (raise (raise h))
      (liftPairs .raw (liftPairs .raw p)) (raiseMatch (raiseMatch m))
    apply t.allI.allI.enlarge
    · simp only [formulaRank_all,stepRank]; decide
    · decide
  apply (a.andI (rootEdge h (p.enlarge le_rfl (by decide)))).enlarge
  · simp only [formulaRank,soundRank,edgeRank]; decide
  · decide

private theorem extendPair (p : pairs Γ 143) (m : Deduction Γ (matchBoth x y) 64 32)
    (small : F.length ≤ 100) (short : Γ.length ≤ 100) :
    Deduction Γ (ep x y) 16000 1720 := by
  let Δ := classLaw (predicate x y) :: liftHyps .cls Γ
  have i : Ref Δ (law .here (liftC x) (liftC y)) := by
    rw [← lawAtClass]; exact .here
  have t : Deduction Δ (matchBoth (liftC x) (liftC y)) 64 34 := by
    have w := m.lift .cls
    rw [Compose.weaken,rBoth] at w
    exact w.weaken _
  have r := certificate (.there i) (((liftPairs .cls p).weaken _).weaken
    (matchBoth (liftC x) (liftC y))) .here
  have k : Deduction Δ (packet .here (liftC x) (liftC y)) 16000 1704 := by
    apply (t.cut r).enlarge
    · simp only [formulaRank,bothRank,packetRank]; decide
    · decide
  have cheap : formulaRank (predicate x y) ≤ 1000 := (blockRank ..).le.trans (by decide)
  exact (byClass (x:=x) (y:=y) (predicate x y) small short cheap k).enlarge le_rfl (by decide)

private theorem columnRank (x y : R F) : formulaRank (col x y) ≤ 22 := by
  have := memRank .here (up y)
  simp only [col,formulaRank_all,formulaRank,litRank,up] at *
  omega

theorem byColumns (x y : R F) (p : pairs Γ 141)
    (small : F.length ≤ 100) (short : Γ.length ≤ 98) :
    Deduction Γ (merge x y) 16000 14000 := by
  let Δ := col y x :: col x y :: Γ
  have a : Deduction Δ (flow x y) 64 24 := fromColumn (.there .here)
  have b : Deduction Δ (flow y x) 64 24 := fromColumn .here
  have m : Deduction Δ (matchBoth x y) 64 32 := by
    apply (a.andI b).enlarge
    · simp only [formulaRank,flowRank]; decide
    · decide
  have k : Δ.length ≤ 100 := by simp only [Δ,List.length_cons]; omega
  have d := extendPair ((p.weaken _).weaken _) m small k
  apply d.intro.intro.enlarge
  · have u := columnRank x y
    have v := columnRank y x
    have e := epRank x y
    simp only [formulaRank]; omega
  · decide

end Merge

namespace Input
open Source.Forcing.Realize.Critical

theorem extension : Deduction (inside context) (merge Y X) 16000 14000 :=
  Merge.byColumns Y X (pairsInside.enlarge le_rfl (by decide)) (by decide) (by decide)

/-- All three class constructions take place in the original graph context. -/
theorem transferAtSetup :
    Deduction ForcedFinish.start (Line.read ForcedFinish.Link.Accept.transferF Fin.elim0)
      16384 16384 :=
  atSetup diagonal extension comp

end Input
end Q5Bounds.Frontend.CodeInduction.Quot
end
