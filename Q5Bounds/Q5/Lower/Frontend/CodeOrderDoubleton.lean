import Q5Bounds.Q5.Lower.Frontend.CodeOrderTransport

/-! # Membership and case analysis in the three doubletons of an ordered pair -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

variable {r : HF.Formula n} {f : Nat}

private theorem orLeft (t : Pf Γ p d) (hp : depth p ≤ 2) (hq : depth q ≤ 2) :
    Pf Γ (orF p q) (d+16) := by
  let neg := p.imp .bot
  have b : Pf (neg :: Γ) neg 0 := get List.mem_cons_self
  have c := extra (q.imp .bot) (ap b (extra neg t))
  apply c.impI.classical.impI.enlarge
  · simp only [price,neg,depth,K]
    omega
  · omega

private theorem orRight (t : Pf Γ q d) (hp : depth p ≤ 2) (hq : depth q ≤ 2) :
    Pf Γ (orF p q) (d+16) := by
  apply (extra (p.imp .bot) t).impI.enlarge
  · simp only [price,depth,K]
    omega
  · omega

theorem orCases (t : Pf Γ (orF p q) d)
    (a : Pf (p :: Γ) r e) (b : Pf (q :: Γ) r f)
    (hp : depth p ≤ 2) (hq : depth q ≤ 2) (hr : depth r ≤ 4) :
    Pf Γ r (max d (max e f)+24) := by
  let neg := r.imp .bot
  have h : Pf (neg :: Γ) neg 0 := get List.mem_cons_self
  have u : Pf (p :: neg :: Γ) r e := a.weaken (by
    intro v i
    rcases List.mem_cons.mp i with rfl | j
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ j))
  have nq := (ap (extra p h) u).impI
  have out := (extra neg t).mp nq
  have bad := h.mp ((b.impI.weaken (Θ:=neg :: Γ) (fun _ i => .tail _ i)).mp out)
  apply bad.impI.classical.enlarge
  · simp only [neg,price,depth,K]
    omega
  · omega

theorem EqEnv.leftMem (a : EqEnv Γ) (t : Pf Γ (doubleton x y z) 48) :
    Pf Γ (.mem x z) 80 := by
  have hit : Pf Γ (andF ((HF.Formula.mem x z).imp (orF (.eq x x) (.eq x y)))
      ((orF (.eq x x) (.eq x y)).imp (.mem x z))) 50 :=
    (t.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (hit.right (of_decide_eq_true rfl))
    (orLeft (a.refl x) (of_decide_eq_true rfl) (of_decide_eq_true rfl))) (by decide)

theorem EqEnv.rightMem (a : EqEnv Γ) (t : Pf Γ (doubleton x y z) 48) :
    Pf Γ (.mem y z) 80 := by
  have hit : Pf Γ (andF ((HF.Formula.mem y z).imp (orF (.eq y x) (.eq y y)))
      ((orF (.eq y x) (.eq y y)).imp (.mem y z))) 50 :=
    (t.allE y).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (hit.right (of_decide_eq_true rfl))
    (orRight (a.refl y) (of_decide_eq_true rfl) (of_decide_eq_true rfl))) (by decide)

theorem doubletonOut (t : Pf Γ (doubleton x y z) 48) (u : Pf Γ (.mem w z) d) :
    Pf Γ (orF (.eq w x) (.eq w y)) (max d 74+1) := by
  have hit : Pf Γ (andF ((HF.Formula.mem w z).imp (orF (.eq w x) (.eq w y)))
      ((orF (.eq w x) (.eq w y)).imp (.mem w z))) 50 :=
    (t.allE w).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (hit.left (of_decide_eq_true rfl)) u) (by omega)

theorem singletonOut (t : Pf Γ (doubleton x x z) 48) (u : Pf Γ (.mem w z) d) :
    Pf Γ (.eq w x) (max d 74+25) :=
  pad (orCases (doubletonOut t u) (get (d:=0) List.mem_cons_self)
    (get (d:=0) List.mem_cons_self) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

theorem EqEnv.move (a : EqEnv Γ) (b : Pf Γ (.eq x y) 0) (c : Pf Γ (.mem z x) 80) :
    Pf Γ (.mem z y) 81 := ap (a.mem (a.refl z) b) c

theorem EqEnv.back (a : EqEnv Γ) (b : Pf Γ (.eq x y) 0) (c : Pf Γ (.mem z y) 80) :
    Pf Γ (.mem z x) 81 := ap (a.mem (a.refl z) (a.symm b)) c

structure Parts (Γ : List (HF.Formula n)) (x y w s b : Fin n) : Prop where
  singleton : Pf Γ (doubleton x x s) 48
  both : Pf Γ (doubleton x y b) 48
  outer : Pf Γ (doubleton s b w) 48

variable {s b t c : Fin n}

theorem Parts.first (a : Parts Γ x y w s b) (j : Parts Γ u v w t c)
    (h : EqEnv Γ) : Pf Γ (.eq x u) 160 := by
  have tw := doubletonOut a.outer (h.leftMem j.outer)
  have xs := h.leftMem a.singleton
  have xb := h.leftMem a.both
  have x₁ : Pf (.eq t s :: Γ) (.mem x t) 81 :=
    (h.push _).back (get List.mem_cons_self) (extra _ xs)
  have x₂ : Pf (.eq t b :: Γ) (.mem x t) 81 :=
    (h.push _).back (get List.mem_cons_self) (extra _ xb)
  have xt := orCases tw x₁ x₂ (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (singletonOut j.singleton xt) (by decide)

theorem Parts.union (a : Parts Γ x y w s b) (j : Parts Γ u v w t c)
    (h : EqEnv Γ) : Pf Γ (orF (.eq y u) (.eq y v)) 160 := by
  have bw := doubletonOut j.outer (h.rightMem a.outer)
  have yb := h.rightMem a.both
  have y₁ : Pf (.eq b t :: Γ) (.mem y t) 81 :=
    (h.push _).move (get List.mem_cons_self) (extra _ yb)
  have y₂ : Pf (.eq b c :: Γ) (.mem y c) 81 :=
    (h.push _).move (get List.mem_cons_self) (extra _ yb)
  have r₁ := orLeft (q:=.eq y v) (singletonOut (extra _ j.singleton) y₁)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have r₂ := doubletonOut (extra _ j.both) y₂
  exact pad (orCases bw r₁ r₂ (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem Parts.second (a : Parts Γ x y w s b) (j : Parts Γ u v w t c)
    (h : EqEnv Γ) : Pf Γ (.eq y v) 256 := by
  have yu := a.union j h
  have vx := j.union a h
  let Δ := HF.Formula.eq y u :: Γ
  have yx := (h.push (.eq y u)).trans (get (d:=0) List.mem_cons_self)
    (extra _ (j.first a h))
  have x₁ : Pf (.eq v x :: Δ) (.eq y v) 176 :=
    (h.push _ |>.push _).trans (extra _ yx) ((h.push _ |>.push _).symm
      (get (d:=0) List.mem_cons_self))
  have x₂ : Pf (.eq v y :: Δ) (.eq y v) 5 :=
    (h.push _ |>.push _).symm (get (d:=0) List.mem_cons_self)
  have r := orCases (extra _ vx) x₁ x₂ (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (orCases yu r (get (d:=0) List.mem_cons_self)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Order
end
