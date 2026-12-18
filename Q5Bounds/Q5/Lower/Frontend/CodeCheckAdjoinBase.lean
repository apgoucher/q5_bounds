import Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoinMono

/-! # The set obtained by adjoining one element

The element is the middle argument. Membership is specified in the same
order as in the ground successor formula.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K N ap get pad carry comp)
open Order.Compose (Hit Goal done sub)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {g h p t a b x y z : Fin n}

def atElement (g p h t : Fin n) :=
  let a := orF (.mem t g) (.eq t p)
  andF ((HF.Formula.mem t h).imp a) (a.imp (.mem t h))

def adjoin (g p h : Fin n) : HF.Formula n :=
  .all (atElement g.succ p.succ h.succ 0)

theorem mapAdjoin (i : Force.extend f Γ Δ) (u : Pf Γ (adjoin g p h) d) :
    Pf Δ (adjoin (f g) (f p) (f h)) d := carry i u

theorem atAdjoin (u : Pf Γ (adjoin g p h) d) (t : Fin n) :
    Hit Γ (atElement g p h t) (d+2) :=
  (Hit.mk u (of_decide_eq_true rfl)).atSlot t

theorem oldMember (u : Pf Γ (adjoin g p h) d) (m : Pf Γ (.mem t g) e) :
    Pf Γ (.mem t h) (max d e+27) := by
  let D := N (.eq t p) :: N (.mem t g) :: Γ
  have r : Pf D (N (.mem t g)) 0 := get (.tail _ List.mem_cons_self)
  have b := ap r (m.weaken fun _ i => .tail _ (.tail _ i))
  have q : Pf Γ (orF (.mem t g) (.eq t p)) (e+13) := by
    apply b.impI.classical.impI.enlarge _ (by omega)
    simp only [price,depth,K]; omega
  exact pad (ap (atAdjoin u t).right.pf q) (by omega)

theorem newMember (E : Order.EqEnv Γ) (u : Pf Γ (adjoin g p h) d) :
    Pf Γ (.mem p h) (d+27) := by
  have q : Pf Γ (orF (.mem p g) (.eq p p)) 4 :=
    ((E.push (N (.mem p g))).refl p).impI.enlarge
      (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  exact pad (ap (atAdjoin u p).right.pf q) (by omega)

theorem subsetOfAdjoin (u : Pf Γ (adjoin g p h) d) :
    Pf Γ (sub g h) (d+33) := by
  have i := Order.added (.mem 0 g.succ) Γ
  have v := oldMember (t:=0) (mapAdjoin i u) (get (d:=0) List.mem_cons_self)
  have g' : Goal Γ (sub g h) (max d 0+27+2+4) := (done v).imp.all
  exact pad (g' (of_decide_eq_true rfl)) (by omega)

theorem entryIntro (k : Pf Γ (ordered x y t) d) (m : Pf Γ (.mem t h) e) :
    Pf Γ (entry h x y) (max d e+36) := by
  have r : Goal Γ (entry h x y) (max d e+36) := by
    refine Goal.witness t ?_
    rw [Line.rename_and,orderedEq,rename]
    exact (done k).leftRight (done m)
  exact r ((entDepth ..).trans (by decide))

theorem adjoinEntry (E : Order.EqEnv Γ) (u : Pf Γ (adjoin g p h) d)
    (k : Pf Γ (ordered a z p) e) :
    Pf Γ (entry h a z) (max d e+63) :=
  pad (entryIntro k (newMember E u)) (by omega)

/-- Use either branch of the ground disjunction under an arbitrary goal. -/
theorem casesOr {A B R : HF.Formula n} (s : Hit Γ (orF A B) d)
    (r : depth R ≤ 430) (l : Pf (A :: Γ) R e) (z : Pf (B :: Γ) R j) :
    Pf Γ R (max d (max e j)+20) := by
  have v := s.size
  change depth ((N A).imp B) ≤ 430 at v
  let D := N R :: Γ
  have no : Pf D (N R) 0 := get List.mem_cons_self
  have n : Pf D (N A) (e+3) := by
    have t : Pf (A :: D) R e := l.weaken (fun _ i => by
      rcases List.mem_cons.mp i with rfl | i
      · exact List.mem_cons_self
      · exact .tail _ (.tail _ i))
    apply (ap (Order.extra A no) t).impI.enlarge _ (by omega)
    simp only [depth,price,K] at v ⊢; omega
  have b := ap (Order.extra (N R) s.pf) n
  have pos : Pf Γ (B.imp R) (j+2) := by
    apply z.impI.enlarge _ le_rfl
    simp only [depth,price,K] at v ⊢; omega
  have ans := ap (Order.extra (N R) pos) b
  apply (ap no ans).impI.classical.enlarge _ (by omega)
  simp only [depth,price,K]; omega

end Q5Bounds.Frontend.SetProof.Decide.Graph
end
