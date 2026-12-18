import Q5Bounds.Q5.Lower.Frontend.CodeQuotComposeRead

/-! # Matching children through the intermediate point -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open Graph
namespace Compose
variable {G : Ctx} {a b c : C F} {x y z u v w : R F}

theorem liftSound (s : Kind) (h : Deduction Γ (Graph.sound c) k d) :
    Deduction (liftHyps s Γ) (Graph.sound (.there c)) k (d+1) := by
  have t := h.lift s
  rw [weaken,rSound] at t
  exact t

theorem advance (h : Deduction Γ (Graph.sound c) 6000 200)
    (e : Deduction Γ (Graph.edge c x y) 6000 200) :
    Deduction Γ ((forth c x y).conj (back c x y)) 6000 210 := by
  unfold Graph.sound at h
  have l : Deduction Γ ((Graph.step (up c) (up x) .here).forallFreeTop Kind.raw) 6000 201 := by
    have m := h.allE (nm x)
    rw [atRaw,rename_forall,rStep] at m
    apply m.enlarge
    · simp only [formulaRank_all,stepRank]
      decide
    · exact le_rfl
  have r : Deduction Γ (Graph.step c x y) 6000 202 := by
    have m := l.allE (nm y)
    rw [atRaw,rStep] at m
    apply m.enlarge
    · rw [stepRank]
      decide
    · exact le_rfl
  unfold Graph.step at r
  exact (r.mp e).enlarge (by decide) (by decide)

theorem followRight (h : Deduction Γ (forth c x y) 6000 300)
    (l : Deduction Γ (lit u x) 6000 300) :
    Deduction Γ (rightMatch c u y) 6000 310 := by
  unfold forth at h
  have v := h.allE (nm u)
  rw [atRaw,rImp,rRight] at v
  apply (v.mp l).enlarge
  · simp only [formulaRank,litRank,rightRank]
    decide
  · decide

theorem followLeft (h : Deduction Γ (back c x y) 6000 300)
    (l : Deduction Γ (lit u y) 6000 300) :
    Deduction Γ (leftMatch c x u) 6000 310 := by
  unfold back at h
  have v := h.allE (nm u)
  rw [atRaw,rImp,rLeft] at v
  apply (v.mp l).enlarge
  · simp only [formulaRank,litRank,leftRank]
    decide
  · decide

private theorem finishRight (p : Pairs Γ 154) (h : Deduction Γ (law a b c) 6000 196)
    (f : Deduction Γ (Graph.edge a u v) 6000 498)
    (g : Deduction Γ (rightMatch b v z) 6000 310) :
    Deduction Γ (rightMatch c u z) 6000 1530 := by
  let q := (lit .here (up z)).conj (Graph.edge (up b) (up v) .here)
  let Δ := q :: liftHyps .raw Γ
  have w : Deduction Δ q 0 0 := .hyp .here
  unfold q at w
  have l : Deduction Δ (lit .here (up z)) 32 1 := by
    apply w.left.enlarge
    · simp only [formulaRank,litRank,edgeRank]
      decide
    · exact le_rfl
  have t : Deduction Δ (Graph.edge (up b) (up v) .here) 6000 500 := by
    apply w.right.enlarge
    · simp only [formulaRank,litRank,edgeRank]
      decide
    · decide
  have s := (liftEdge .raw f).weaken q
  have m := insertEdge ((liftPairs .raw p).weaken q) ((liftLaw h).weaken q) s t
  let goal := (lit .here (up z)).conj (Graph.edge (up c) (up u) .here)
  have r : Deduction Δ goal 6000 1515 := by
    apply (l.andI m).enlarge
    · simp only [formulaRank,litRank,edgeRank]
      decide
    · decide
  obtain ⟨j,js,jt⟩ := r
  have o : Deduction Δ ((rightMatch c u z).weakenFree Kind.raw) 6000 1520 := by
    refine ⟨j.exIHere,?_,?_⟩
    · erw [rank_exIHere]
      simp only [goal,formulaRank,litRank,edgeRank]
      exact max_le js (by decide)
    · erw [height_exIHere]
      omega
  unfold rightMatch at g
  apply (g.exE (q := rightMatch c u z) o).enlarge
  · simp only [formulaRank,litRank,edgeRank,rightRank]
    decide
  · decide

theorem relayRight (p : Pairs Γ 152) (h : Deduction Γ (law a b c) 6000 194)
    (f : Deduction Γ (rightMatch a u y) 6000 310)
    (g : Deduction Γ (forth b y z) 6000 250) :
    Deduction Γ (rightMatch c u z) 6000 1540 := by
  let q := (lit .here (up y)).conj (Graph.edge (up a) (up u) .here)
  let Δ := q :: liftHyps .raw Γ
  have k : Deduction Δ q 0 0 := .hyp .here
  unfold q at k
  have l : Deduction Δ (lit .here (up y)) 6000 300 := by
    apply k.left.enlarge
    · simp only [formulaRank,litRank,edgeRank]
      decide
    · decide
  have t : Deduction Δ (Graph.edge (up a) (up u) .here) 6000 498 := by
    apply k.right.enlarge
    · simp only [formulaRank,litRank,edgeRank]
      decide
    · decide
  have v := (g.lift .raw).weaken q
  rw [weaken,rForth] at v
  have d := followRight (v.enlarge le_rfl (by decide)) l
  have b : Deduction Δ ((rightMatch c u z).weakenFree Kind.raw) 6000 1530 := by
    rw [weaken,rRight]
    exact finishRight ((liftPairs .raw p).weaken q) ((liftLaw h).weaken q) t d
  unfold rightMatch at f
  apply (f.exE (q := rightMatch c u z) b).enlarge
  · simp only [formulaRank,litRank,edgeRank,rightRank]
    decide
  · decide

private theorem finishLeft (p : Pairs Γ 154) (h : Deduction Γ (law a b c) 6000 196)
    (f : Deduction Γ (Graph.edge b v w) 6000 498)
    (g : Deduction Γ (leftMatch a x v) 6000 310) :
    Deduction Γ (leftMatch c x w) 6000 1530 := by
  let q := (lit .here (up x)).conj (Graph.edge (up a) .here (up v))
  let Δ := q :: liftHyps .raw Γ
  have r₀ : Deduction Δ q 0 0 := .hyp .here
  unfold q at r₀
  have l : Deduction Δ (lit .here (up x)) 32 1 := by
    apply r₀.left.enlarge
    · simp only [formulaRank,litRank,edgeRank]
      decide
    · exact le_rfl
  have t : Deduction Δ (Graph.edge (up a) .here (up v)) 6000 500 := by
    apply r₀.right.enlarge
    · simp only [formulaRank,litRank,edgeRank]
      decide
    · decide
  have s := (liftEdge .raw f).weaken q
  have m := insertEdge ((liftPairs .raw p).weaken q) ((liftLaw h).weaken q) t s
  let goal := (lit .here (up x)).conj (Graph.edge (up c) .here (up w))
  have r : Deduction Δ goal 6000 1515 := by
    apply (l.andI m).enlarge
    · simp only [formulaRank,litRank,edgeRank]
      decide
    · decide
  obtain ⟨j,js,jt⟩ := r
  have o : Deduction Δ ((leftMatch c x w).weakenFree Kind.raw) 6000 1520 := by
    refine ⟨j.exIHere,?_,?_⟩
    · erw [rank_exIHere]
      simp only [goal,formulaRank,litRank,edgeRank]
      exact max_le js (by decide)
    · erw [height_exIHere]
      omega
  unfold leftMatch at g
  apply (g.exE (q := leftMatch c x w) o).enlarge
  · simp only [formulaRank,litRank,edgeRank,leftRank]
    decide
  · decide

theorem relayLeft (p : Pairs Γ 152) (h : Deduction Γ (law a b c) 6000 194)
    (f : Deduction Γ (leftMatch b y w) 6000 310)
    (g : Deduction Γ (back a x y) 6000 250) :
    Deduction Γ (leftMatch c x w) 6000 1540 := by
  let q := (lit .here (up y)).conj (Graph.edge (up b) .here (up w))
  let Δ := q :: liftHyps .raw Γ
  have k : Deduction Δ q 0 0 := .hyp .here
  unfold q at k
  have l : Deduction Δ (lit .here (up y)) 6000 300 := by
    apply k.left.enlarge
    · simp only [formulaRank,litRank,edgeRank]
      decide
    · decide
  have t : Deduction Δ (Graph.edge (up b) .here (up w)) 6000 498 := by
    apply k.right.enlarge
    · simp only [formulaRank,litRank,edgeRank]
      decide
    · decide
  have v := (g.lift .raw).weaken q
  rw [weaken,rBack] at v
  have d := followLeft (v.enlarge le_rfl (by decide)) l
  have b : Deduction Δ ((leftMatch c x w).weakenFree Kind.raw) 6000 1530 := by
    rw [weaken,rLeft]
    exact finishLeft ((liftPairs .raw p).weaken q) ((liftLaw h).weaken q) t d
  unfold leftMatch at f
  apply (f.exE (q := leftMatch c x w) b).enlarge
  · simp only [formulaRank,litRank,edgeRank,leftRank]
    decide
  · decide

end Compose
end Q5Bounds.Frontend.CodeInduction.Quot
end
