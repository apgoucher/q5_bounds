import Q5Bounds.Q5.Lower.Frontend.CodeQuotComposeTable

/-! # Recovering the intermediate point by uniqueness of both coordinates -/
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

open private fwd from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

private theorem changeArg {p : Form (.raw :: F)}
    (e : Deduction Γ (.equal (nm x) (nm y)) 1200 1100)
    (r : formulaRank p = 8) (h : Deduction Γ (p.instantiateFreeTop (nm x)) 1200 d) :
    Deduction Γ (p.instantiateFreeTop (nm y)) 1200 (max d 1101 + 1) := by
  obtain ⟨u,m,n⟩ := e
  obtain ⟨v,a,b⟩ := h
  refine ⟨u.eqSubst p v,?_,?_⟩
  · rw [rank_eqSubst,r]
    omega
  · rw [height_eqSubst]
    omega

private theorem decoded (w : Deduction Γ (recordAt a b u v z) 0 0)
    (r : Deduction Γ (coord (nm x) (nm y) (nm z)) 64 32) :
    Deduction Γ (link a b x y) 1200 1150 := by
  unfold recordAt at w
  have e := uniqueAt (Γ:=Γ) u v x y z
  unfold determined at e
  have f := (e.mp w.left).mp r
  have l : Deduction Γ (.equal (nm u) (nm x)) 1200 1100 := by
    apply f.left.enlarge
    · simp only [formulaRank,rank_coord,linkRank]
      decide
    · decide
  have j : Deduction Γ (.equal (nm v) (nm y)) 1200 1100 := by
    apply f.right.enlarge
    · simp only [formulaRank,rank_coord,linkRank]
      decide
    · decide
  have i : Deduction Γ (link a b x v) 1200 1111 := by
    let p := link (up a) (up b) .here (up v)
    have d : Deduction Γ (p.instantiateFreeTop (nm u)) 1200 1110 := by
      erw [atRaw,rLink]
      apply w.right.enlarge
      · simp only [formulaRank,rank_coord,linkRank]
        decide
      · decide
    have t := changeArg l (linkRank _ _ _ _) d
    erw [atRaw,rLink] at t
    exact t
  let p := link (up a) (up b) (up x) .here
  have d : Deduction Γ (p.instantiateFreeTop (nm v)) 1200 1111 := by
    erw [atRaw,rLink]
    exact i
  have t := changeArg j (linkRank _ _ _ _) d
  erw [atRaw,rLink] at t
  exact t.enlarge le_rfl (by decide)

private theorem liftCoord (h : Deduction Γ (coord (nm x) (nm y) (nm z)) k d) :
    Deduction (liftHyps .raw Γ) (coord (nm (up x)) (nm (up y)) (nm (up z))) k (d+1) := by
  have t := h.lift .raw
  rw [weaken,rCoord] at t
  exact t

private theorem fromTable (h : Deduction Γ (table a b z) 6000 210)
    (r : Deduction Γ (coord (nm x) (nm y) (nm z)) 64 28) :
    Deduction Γ (link a b x y) 6000 1200 := by
  let row := onRow (up a) (up b) .here (up z)
  let point := recordAt (up (up a)) (up (up b)) (up .here) .here (up (up z))
  let Δ := row :: liftHyps .raw Γ
  let Θ := point :: liftHyps .raw Δ
  have t : Deduction Θ point 0 0 := .hyp .here
  have k := decoded t ((liftCoord ((liftCoord r).weaken row)).weaken point)
  have p : Deduction Δ (point.existsFreeTop Kind.raw) 0 0 := .hyp .here
  have w : Deduction Δ (link (up a) (up b) (up x) (up y)) 1200 1160 := by
    let q := link (up a) (up b) (up x) (up y)
    have d : Deduction Θ (q.weakenFree Kind.raw) 1200 1150 := by
      erw [weaken,rLink]
      exact k
    apply (p.exE (q := q) d).enlarge
    · simp only [point,q,recordAtRank,linkRank]
      decide
    · decide
  have v : Deduction Δ ((link a b x y).weakenFree Kind.raw) 1200 1160 := by
    rw [weaken,rLink]
    exact w
  unfold table at h
  apply (h.exE (q := link a b x y) v).enlarge
  · simp only [onRowRank,linkRank]
    decide
  · decide

theorem readEdge (h : Deduction Γ (law a b c) 6000 198)
    (w : Deduction Γ (Graph.edge c x y) 0 0) :
    Deduction Γ (link a b x y) 6000 1210 := by
  let Δ := coded c x y :: liftHyps .raw Γ
  have d : Deduction Δ (coded c x y) 0 0 := .hyp .here
  unfold coded at d
  have r : Deduction Δ (coord (nm (up x)) (nm (up y)) top) 64 28 := by
    apply d.left.enlarge
    · simp only [formulaRank,rank_coord,rank_belongs]
      decide
    · decide
  have m : Deduction Δ (table (up a) (up b) .here) 6000 210 := by
    apply ((fwd (useLaw ((liftLaw h).weaken (coded c x y)) .here)).mp d.right).enlarge
    · simp only [formulaRank,rank_coord,rank_belongs,tableRank]
      decide
    · decide
  have v : Deduction Δ ((link a b x y).weakenFree Kind.raw) 6000 1200 := by
    rw [weaken,rLink]
    exact fromTable m r
  unfold Graph.edge at w
  apply (w.exE (q := link a b x y) v).enlarge
  · simp only [codedRank,linkRank]
    decide
  · decide

end Compose
end Q5Bounds.Frontend.CodeInduction.Quot
end
