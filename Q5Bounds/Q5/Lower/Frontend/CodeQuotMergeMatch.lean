import Q5Bounds.Q5.Lower.Frontend.CodeQuotMergeFlow

/-! # Member matching for certified edges and the two given columns -/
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

open Compose (rImp rConj rEdge rSound rForth rBack rStep rightRank leftRank atRaw)
open Source.Forcing.Realize.Critical.Local.Owner (opened)

private theorem openSound (x y : R F) (s : Deduction Γ (sound c) 64 1) :
    Deduction Γ (Graph.step c x y) 64 3 := by
  have t := s.allE (b:=(Graph.step (up (up c)) (up .here) .here).forallFreeTop Kind.raw)
    (nm x)
  rw [atRaw,rename_forall,rStep] at t
  have r := t.allE (nm y)
  rw [atRaw,rStep] at r
  apply r.enlarge _ le_rfl
  simp only [formulaRank_all,stepRank]; decide

private theorem bothPacket (h : Deduction Γ (packet c x y) 0 0) :
    Deduction Γ (matchBoth x y) 64 30 := by
  have s : Deduction Γ (sound c) 64 1 := by
    apply h.left.enlarge _ le_rfl
    simp only [formulaRank,soundRank,edgeRank]; decide
  have e : Deduction Γ (edge c x y) 64 1 := by
    apply h.right.enlarge _ le_rfl
    simp only [formulaRank,soundRank,edgeRank]; decide
  have w := (openSound x y s).mp e
  have t := s.lift .raw
  rw [Compose.weaken,rSound] at t
  have f : Deduction Γ (flow x y) 64 26 := by
    let p := lit .here (up x)
    have b : Deduction (p :: liftHyps .raw Γ) (rightMatch (up c) .here (up y)) 64 12 := by
      have a := opened (D:=(lit .here (up x)).imp (rightMatch (up c) .here (up y))) w.left
      apply ((a.weaken p).mp (.hyp .here)).enlarge
      · simp only [formulaRank,forthRank,backRank,litRank,rightRank]; decide
      · decide
    apply (viaForth ((t.weaken p).enlarge le_rfl (by decide)) b).intro.allI.enlarge _ le_rfl
    simp only [p,formulaRank,litRank,trackRank]; decide
  have b : Deduction Γ (flow y x) 64 26 := by
    let p := lit .here (up y)
    have a : Deduction (p :: liftHyps .raw Γ) (leftMatch (up c) (up x) .here) 64 12 := by
      have r := opened (D:=(lit .here (up y)).imp (leftMatch (up c) (up x) .here)) w.right
      apply ((r.weaken p).mp (.hyp .here)).enlarge
      · simp only [formulaRank,forthRank,backRank,litRank,leftRank]; decide
      · decide
    apply (viaBack ((t.weaken p).enlarge le_rfl (by decide)) a).intro.allI.enlarge _ le_rfl
    simp only [p,formulaRank,litRank,trackRank]; decide
  apply (f.andI b).enlarge
  · simp only [formulaRank,flowRank]; decide
  · decide

theorem fromReady (h : Ref Γ (ready x y)) :
    Deduction Γ (matchBoth x y) 64 36 := by
  have d : Deduction Γ ((packet .here (liftC x) (liftC y)).existsFreeTop Kind.cls) 0 0 := .hyp h
  let Δ := packet .here (liftC x) (liftC y) :: liftHyps .cls Γ
  have t : Deduction Δ ((matchBoth x y).weakenFree Kind.cls) 64 30 := by
    rw [Compose.weaken,rBoth]
    exact bothPacket (c:=.here) (.hyp .here)
  apply (d.exE (q:=matchBoth x y) t).enlarge
  · simp only [packetRank,bothRank]; decide
  · decide

open private Merge.finishTrack from Q5Bounds.Q5.Lower.Frontend.CodeQuotMergeFlow

private theorem fromMem (h : Deduction Γ (mem u y) 64 6) :
    Deduction Γ (track u y) 64 22 := by
  rw [memOpen] at h
  let Δ := pick u y :: liftHyps .raw Γ
  have h' : Deduction Δ (pick u y) 0 0 := .hyp .here
  unfold pick at h'
  rw [epOpen] at h'
  have a : Deduction Δ (lit .here (up y)) 64 4 := by
    apply h'.left.enlarge
    · simp only [formulaRank,litRank,formulaRank_ex,packetRank]; decide
    · decide
  have b : Deduction Δ (either (up u) .here) 64 12 := by
    have r : Deduction Δ (ready (up u) .here) 64 1 := by
      apply h'.right.enlarge _ le_rfl
      simp only [formulaRank,litRank,formulaRank_ex,packetRank]; decide
    apply (orL r).enlarge
    · simp only [formulaRank,readyRank]; decide
    · decide
  have p : Deduction Δ ((track u y).weakenFree Kind.raw) 64 16 := by
    rw [Compose.weaken,rTrack]; exact Merge.finishTrack a b
  apply (h.exE (b:=pick u y) (q:=track u y) p).enlarge
  · rw [trackRank]
    have := pickRank u y
    omega
  · decide

theorem fromColumn (h : Ref Γ (col x y)) :
    Deduction Γ (flow x y) 64 24 := by
  let p := lit .here (up x)
  have t : Deduction (p :: liftHyps .raw Γ) (mem .here (up y)) 64 6 := by
    have a := opened (D:=p.imp (mem .here (up y))) (Deduction.hyp h)
    apply ((a.weaken p).mp (.hyp .here)).enlarge
    · have := memRank .here (up y)
      simp only [p,litRank,formulaRank]; omega
    · decide
  apply (fromMem t).intro.allI.enlarge _ le_rfl
  simp only [p,litRank,trackRank,formulaRank]; decide

end Merge
end Q5Bounds.Frontend.CodeInduction.Quot
end
