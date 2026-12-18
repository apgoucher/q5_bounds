import Q5Bounds.Q5.Lower.Frontend.CodeQuotMergeClass

/-! # Installing each permitted edge in the class

Uniqueness of the two coordinates makes a single reading sufficient
to certify every reading of the same code. -/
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

open Compose (atRaw rCoord rEdge)

theorem subst {p : Form (.raw :: F)} (e : Deduction Γ (Diagonal.same a b) 1100 1040)
    (h : Deduction Γ (p.instantiateFreeTop (nm a)) 1100 d) (r : formulaRank p ≤ 100) :
    Deduction Γ (p.instantiateFreeTop (nm b)) 1100 (max d 1041 + 1) := by
  obtain ⟨u,ur,uh⟩ := e
  obtain ⟨w,wr,wh⟩ := h
  refine ⟨u.eqSubst p w,?_,?_⟩
  · rw [rank_eqSubst]; omega
  · rw [height_eqSubst]; omega

private theorem transport (h : Deduction Γ (link x y a b) 128 8)
    (ha : Deduction Γ (Diagonal.same a u) 1100 1040)
    (hb : Deduction Γ (Diagonal.same b v) 1100 1040) :
    Deduction Γ (link x y u v) 1100 1050 := by
  let p := link (up x) (up y) .here (up b)
  have g : Deduction Γ (p.instantiateFreeTop (nm a)) 1100 8 := by
    rw [atRaw,rLink]; exact h.enlarge (by decide) le_rfl
  have t := subst (p:=p) ha g ((linkRank ..).le.trans (by decide))
  rw [atRaw,rLink] at t
  let q := link (up x) (up y) (up u) .here
  have s : Deduction Γ (q.instantiateFreeTop (nm b)) 1100 1042 := by
    rw [atRaw,rLink]; exact t
  have k := subst (p:=q) hb s ((linkRank ..).le.trans (by decide))
  rw [atRaw,rLink] at k
  exact k.enlarge le_rfl (by decide)

private theorem unique (u v : R F) (w : Deduction Γ (coord (nm a) (nm b) (nm z)) 16 6)
    (h : Deduction Γ (link x y a b) 128 7) :
    Deduction Γ (readCode x y z u v) 1100 1051 := by
  let q := coord (nm u) (nm v) (nm z)
  let Δ := q :: Γ
  have i : Deduction Δ q 0 0 := .hyp .here
  have d := (uniqueAt (Γ:=Δ) a b u v z |>.mp (w.weaken _)).mp i
  have l : Deduction Δ (Diagonal.same a u) 1100 1040 := by
    apply d.left.enlarge <;> exact of_decide_eq_true rfl
  have r : Deduction Δ (Diagonal.same b v) 1100 1040 := by
    apply d.right.enlarge <;> exact of_decide_eq_true rfl
  apply (transport (h.weaken _) l r).intro.enlarge _ le_rfl
  simp only [q,formulaRank,rank_coord,linkRank]; decide

private theorem build (w : Deduction Γ (coord (nm a) (nm b) (nm z)) 0 0)
    (h : Deduction Γ (link x y a b) 64 4) :
    Deduction Γ (block x y z) 1100 1053 := by
  let Δ := liftHyps .raw (liftHyps .raw Γ)
  have t : Deduction Δ (coord (nm (up (up a))) (nm (up (up b))) (nm (up (up z)))) 0 2 :=
    (w.lift .raw).lift .raw
  have l : Deduction Δ (link (up (up x)) (up (up y)) (up (up a)) (up (up b))) 64 6 := by
    have w := (h.lift .raw).lift .raw
    simp only [Compose.weaken,rLink] at w
    exact w
  have r := unique (up .here) .here (t.enlarge (by decide) (by decide))
    (l.enlarge (by decide) (by decide))
  apply r.allI.allI.enlarge _ le_rfl
  simp only [formulaRank_all,readRank]; decide

private theorem onCode (h : Ref Γ (law c x y)) (r : Ref Γ (link x y a b)) :
    Deduction (coord (nm (up a)) (nm (up b)) top :: liftHyps .raw Γ)
      ((edge c a b).weakenFree Kind.raw) 1200 1064 := by
  let q := coord (nm (up a)) (nm (up b)) top
  let Δ := q :: liftHyps .raw Γ
  have w : Deduction Δ q 0 0 := .hyp .here
  have l : Deduction Δ (link (up x) (up y) (up a) (up b)) 64 4 := by
    have t := (Deduction.hyp r).lift .raw
    rw [Compose.weaken,rLink] at t
    exact (t.weaken q).enlarge (by decide) (by decide)
  have e := build w l
  have t : Deduction Δ (coded c a b) 1200 1060 := by
    apply (w.andI ((readLaw h q).backward.mp e)).enlarge
    · simp only [q,formulaRank,rank_belongs,predicate,blockRank,rank_coord]; decide
    · decide
  obtain ⟨p,pr,ph⟩ := t
  refine ⟨p.exIHere,?_,?_⟩
  · erw [rank_exIHere,codedRank]; exact max_le pr (by decide)
  · erw [height_exIHere]; omega

abbrev pairs (Γ : Assumptions F) (d : Nat) :=
  Deduction Γ (.fromSentence RawRelationCodes.unorderedPairs) 5961 d

theorem liftPairs (s : Kind) (p : pairs Γ d) : pairs (liftHyps s Γ) (d+1) := by
  cases F <;> exact p.lift s

theorem install (h : Ref Γ (law c x y)) (p : pairs Γ 155)
    (r : Deduction Γ (link x y a b) 128 128) :
    Deduction Γ (edge c a b) 6000 1600 := by
  have q := codeAt a b (pairAll_cost (p.weaken (link x y a b)))
  unfold codeFor at q
  have t := onCode (a:=a) (b:=b) (.there (q:=link x y a b) h) .here
  apply (r.cut (q.exE (q:=edge c a b) t)).enlarge
  · simp only [formulaRank,linkRank,edgeRank,rank_coord]; decide
  · decide

end Merge
end Q5Bounds.Frontend.CodeInduction.Quot
end
