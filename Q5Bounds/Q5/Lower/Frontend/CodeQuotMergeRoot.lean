import Q5Bounds.Q5.Lower.Frontend.CodeQuotMergeMatch
import Q5Bounds.Q5.Lower.Frontend.CodeQuotMergeEdge

/-! # Matching at the additional pair and at all old edges -/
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

open Compose (atRaw)
open private raiseRef from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

theorem splitChoice {p q r : Form F} (h : Ref Γ (p.disj q))
    (l : Deduction (p :: Γ) r 1100 d) (t : Deduction (q :: Γ) r 1100 d)
    (hp : formulaRank p ≤ 100) (hq : formulaRank q ≤ 100) (hr : formulaRank r ≤ 100) :
    Deduction Γ r 1100 (d+4) := by
  obtain ⟨a,ar,ah⟩ := l
  obtain ⟨b,br,bh⟩ := t
  refine ⟨(Proof.hyp h).orE a b,?_,?_⟩
  · simp only [orE,Proof.rank,formulaRank]; omega
  · simp only [orE,height]; omega

theorem fromEither (h : Ref Γ (either a b)) : Deduction Γ (matchBoth a b) 1100 48 := by
  apply splitChoice (p:=ready a b) (q:=ready b a) h
  · exact (fromReady .here).enlarge (by decide) (by decide)
  · have t := fromReady (Γ:=ready b a :: Γ) (x:=b) (y:=a) .here
    apply (t.right.andI t.left).enlarge
    · simp only [formulaRank,flowRank]; decide
    · decide
  · rw [readyRank]; decide
  · rw [readyRank]; decide
  · rw [bothRank]; decide

private theorem fromRoot (m : Ref Γ (matchBoth x y)) (i : Ref Γ (root x y a b)) :
    Deduction Γ (matchBoth a b) 1100 1050 := by
  have l : Deduction Γ (Diagonal.same x a) 1100 1040 := by
    apply (Deduction.hyp i).left.enlarge <;> exact of_decide_eq_true rfl
  have r : Deduction Γ (Diagonal.same y b) 1100 1040 := by
    apply (Deduction.hyp i).right.enlarge <;> exact of_decide_eq_true rfl
  let p := matchBoth .here (up y)
  have u : Deduction Γ (p.instantiateFreeTop (nm x)) 1100 0 := by
    rw [atRaw,rBoth]; exact (Deduction.hyp m).enlarge (by decide) le_rfl
  have v := subst (p:=p) l u ((bothRank ..).le.trans (by decide))
  rw [atRaw,rBoth] at v
  let q := matchBoth (up a) .here
  have t : Deduction Γ (q.instantiateFreeTop (nm y)) 1100 1042 := by
    rw [atRaw,rBoth]; exact v
  have w := subst (p:=q) r t ((bothRank ..).le.trans (by decide))
  rw [atRaw,rBoth] at w
  exact w.enlarge le_rfl (by decide)

theorem fromLink (m : Ref Γ (matchBoth x y)) (i : Ref Γ (link x y a b)) :
    Deduction Γ (matchBoth a b) 1100 1054 := by
  apply splitChoice (p:=either a b) (q:=root x y a b) i
  · exact (fromEither .here).enlarge le_rfl (by decide)
  · exact fromRoot (.there m) .here
  · rw [eitherRank]; decide
  · rw [rootRank]; decide
  · rw [bothRank]; decide

def raiseMatch (i : Ref Γ (matchBoth x y)) :
    Ref (liftHyps .raw Γ) (matchBoth (up x) (up y)) := by
  have j := raiseRef i
  rw [Compose.weaken,rBoth] at j
  exact j

theorem rootEdge (h : Ref Γ (law c x y)) (p : pairs Γ 155) :
    Deduction Γ (edge c x y) 6000 1600 := by
  have a : Deduction Γ (Diagonal.same x x) 0 0 := ⟨Proof.eqRefl _,le_rfl,le_rfl⟩
  have b : Deduction Γ (Diagonal.same y y) 0 0 := ⟨Proof.eqRefl _,le_rfl,le_rfl⟩
  have r : Deduction Γ (root x y x y) 16 2 := (a.andI b).enlarge (of_decide_eq_true rfl) le_rfl
  apply install h p
  apply (orR r).enlarge
  · simp only [formulaRank,rootRank,eitherRank]; decide
  · decide

end Merge
end Q5Bounds.Frontend.CodeInduction.Quot
end
