import Q5Bounds.Q5.Lower.Frontend.CodeOrderTransport
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureIntersection

/-! # Decoding an entry at the rank of the measure argument

The doubleton argument of CodeOrderDoubleton and CodeOrderDecode, specialized
to the measure rank. The equality rules are the rank-parametric Order.AtRank
proofs. Only the four ordinary equality axioms need to survive each binder.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open Order.AtRank (extra)
variable {n d e : Nat} {Γ : List (HF.Formula n)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

abbrev Env (Γ : List (HF.Formula n)) := Order.EqEnv Γ

theorem Env.refl (h : Env Γ) (x : Fin n) : Pr Γ (.eq x x) 2 :=
  Order.AtRank.refl (by decide) h x

theorem Env.symm (h : Env Γ) (a : Pr Γ (.eq x y) d) : Pr Γ (.eq y x) (d+5) :=
  Order.AtRank.symm (by decide) h a

theorem Env.trans (h : Env Γ) (a : Pr Γ (.eq x y) d) (b : Pr Γ (.eq y z) e) :
    Pr Γ (.eq x z) (max d e+8) := Order.AtRank.trans (by decide) h a b

theorem Env.mem (h : Env Γ) (a : Pr Γ (.eq x u) d) (b : Pr Γ (.eq y v) e) :
    Pr Γ (.imp (.mem x y) (.mem u v)) (max d e+10) := Order.AtRank.mem (by decide) h a b

theorem Env.push (a : Env Γ) (p : HF.Formula n) : Env (p :: Γ) :=
  Order.EqEnv.push a p

theorem Env.next (a : Env Γ) (p : HF.Formula (n+1)) :
    Env (p :: Γ.map (rename Fin.succ)) := Order.EqEnv.next a p

variable {r : HF.Formula n} {f : Nat}

private theorem orLeft (t : Pr Γ p d) (hp : depth p ≤ 2) (hq : depth q ≤ 2) :
    Pr Γ (orF p q) (d+16) := by
  let neg := p.imp .bot
  have b : Pr (neg :: Γ) neg 0 := take List.mem_cons_self
  have c := extra (q.imp .bot) (ap b (extra neg t))
  apply c.impI.classical.impI.enlarge
  · simp only [price,neg,depth,R]
    omega
  · omega

private theorem orRight (t : Pr Γ q d) (hp : depth p ≤ 2) (hq : depth q ≤ 2) :
    Pr Γ (orF p q) (d+16) := by
  apply (extra (p.imp .bot) t).impI.enlarge
  · simp only [price,depth,R]
    omega
  · omega

theorem orCases (t : Pr Γ (orF p q) d)
    (a : Pr (p :: Γ) r e) (b : Pr (q :: Γ) r f)
    (hp : depth p ≤ 2) (hq : depth q ≤ 2) (hr : depth r ≤ 4) :
    Pr Γ r (max d (max e f)+24) := by
  let neg := r.imp .bot
  have h : Pr (neg :: Γ) neg 0 := take List.mem_cons_self
  have u : Pr (p :: neg :: Γ) r e := a.weaken (by
    intro v i
    rcases List.mem_cons.mp i with rfl | j
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ j))
  have nq := (ap (extra p h) u).impI
  have out := (extra neg t).mp nq
  have bad := h.mp ((b.impI.weaken (Θ:=neg :: Γ) (fun _ i => .tail _ i)).mp out)
  apply bad.impI.classical.enlarge
  · simp only [neg,price,depth,R]
    omega
  · omega

theorem Env.leftMem (a : Env Γ) (t : Pr Γ (doubleton x y z) 48) :
    Pr Γ (.mem x z) 80 := by
  have hit : Pr Γ (andF ((HF.Formula.mem x z).imp (orF (.eq x x) (.eq x y)))
      ((orF (.eq x x) (.eq x y)).imp (.mem x z))) 50 :=
    (t.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (hit.right (of_decide_eq_true rfl))
    (orLeft (a.refl x) (of_decide_eq_true rfl) (of_decide_eq_true rfl))) (by decide)

theorem Env.rightMem (a : Env Γ) (t : Pr Γ (doubleton x y z) 48) :
    Pr Γ (.mem y z) 80 := by
  have hit : Pr Γ (andF ((HF.Formula.mem y z).imp (orF (.eq y x) (.eq y y)))
      ((orF (.eq y x) (.eq y y)).imp (.mem y z))) 50 :=
    (t.allE y).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (hit.right (of_decide_eq_true rfl))
    (orRight (a.refl y) (of_decide_eq_true rfl) (of_decide_eq_true rfl))) (by decide)

theorem doubletonOut (t : Pr Γ (doubleton x y z) 48) (u : Pr Γ (.mem w z) d) :
    Pr Γ (orF (.eq w x) (.eq w y)) (max d 74+1) := by
  have hit : Pr Γ (andF ((HF.Formula.mem w z).imp (orF (.eq w x) (.eq w y)))
      ((orF (.eq w x) (.eq w y)).imp (.mem w z))) 50 :=
    (t.allE w).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (hit.left (of_decide_eq_true rfl)) u) (by omega)

theorem singletonOut (t : Pr Γ (doubleton x x z) 48) (u : Pr Γ (.mem w z) d) :
    Pr Γ (.eq w x) (max d 74+25) :=
  pad (orCases (doubletonOut t u) (take (d:=0) List.mem_cons_self)
    (take (d:=0) List.mem_cons_self) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

theorem Env.move (a : Env Γ) (b : Pr Γ (.eq x y) 0) (c : Pr Γ (.mem z x) 80) :
    Pr Γ (.mem z y) 81 := ap (a.mem (a.refl z) b) c

theorem Env.back (a : Env Γ) (b : Pr Γ (.eq x y) 0) (c : Pr Γ (.mem z y) 80) :
    Pr Γ (.mem z x) 81 := ap (a.mem (a.refl z) (a.symm b)) c

structure Parts (Γ : List (HF.Formula n)) (x y w s b : Fin n) : Prop where
  singleton : Pr Γ (doubleton x x s) 48
  both : Pr Γ (doubleton x y b) 48
  outer : Pr Γ (doubleton s b w) 48

variable {s b t c : Fin n}

theorem Parts.first (a : Parts Γ x y w s b) (j : Parts Γ u v w t c)
    (h : Env Γ) : Pr Γ (.eq x u) 160 := by
  have tw := doubletonOut a.outer (h.leftMem j.outer)
  have xs := h.leftMem a.singleton
  have xb := h.leftMem a.both
  have x₁ : Pr (.eq t s :: Γ) (.mem x t) 81 :=
    (h.push _).back (take List.mem_cons_self) (extra _ xs)
  have x₂ : Pr (.eq t b :: Γ) (.mem x t) 81 :=
    (h.push _).back (take List.mem_cons_self) (extra _ xb)
  have xt := orCases tw x₁ x₂ (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (singletonOut j.singleton xt) (by decide)

theorem Parts.union (a : Parts Γ x y w s b) (j : Parts Γ u v w t c)
    (h : Env Γ) : Pr Γ (orF (.eq y u) (.eq y v)) 160 := by
  have bw := doubletonOut j.outer (h.rightMem a.outer)
  have yb := h.rightMem a.both
  have y₁ : Pr (.eq b t :: Γ) (.mem y t) 81 :=
    (h.push _).move (take List.mem_cons_self) (extra _ yb)
  have y₂ : Pr (.eq b c :: Γ) (.mem y c) 81 :=
    (h.push _).move (take List.mem_cons_self) (extra _ yb)
  have r₁ := orLeft (q:=.eq y v) (singletonOut (extra _ j.singleton) y₁)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have r₂ := doubletonOut (extra _ j.both) y₂
  exact pad (orCases bw r₁ r₂ (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem Parts.second (a : Parts Γ x y w s b) (j : Parts Γ u v w t c)
    (h : Env Γ) : Pr Γ (.eq y v) 256 := by
  have yu := a.union j h
  have vx := j.union a h
  let Δ := HF.Formula.eq y u :: Γ
  have yx := (h.push (.eq y u)).trans (take (d:=0) List.mem_cons_self)
    (extra _ (j.first a h))
  have x₁ : Pr (.eq v x :: Δ) (.eq y v) 176 :=
    (h.push _ |>.push _).trans (extra _ yx) ((h.push _ |>.push _).symm
      (take (d:=0) List.mem_cons_self))
  have x₂ : Pr (.eq v y :: Δ) (.eq y v) 5 :=
    (h.push _ |>.push _).symm (take (d:=0) List.mem_cons_self)
  have r := orCases (extra _ vx) x₁ x₂ (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (orCases yu r (take (d:=0) List.mem_cons_self)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

private def support (x y w i j : Fin n) :=
  andF (doubleton x x i) (andF (doubleton x y j) (doubleton i j w))

private def witnesses (x y w : Fin n) : HF.Formula (n+2) :=
  support x.succ.succ y.succ.succ w.succ.succ 1 0

private def scope (Γ : List (HF.Formula n)) (x y w : Fin n) :=
  witnesses x y w :: (ex (witnesses x y w) :: Γ.map (rename Fin.succ)).map (rename Fin.succ)

private theorem scopeEnv (h : Env Γ) (x y w : Fin n) : Env (scope Γ x y w) :=
  (h.next (ex (witnesses x y w))).next (witnesses x y w)

private theorem scopeMem (a : p ∈ Γ) (x y w : Fin n) :
    rename Fin.succ (rename Fin.succ p) ∈ scope Γ x y w :=
  .tail _ (List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem a)))

private theorem openOrdered (a : ordered x y w ∈ Γ)
    (b : Pr (scope Γ x y w) (rename Fin.succ (rename Fin.succ p)) d)
    (r : price p + 64 ≤ R) : Pr Γ p (d+96) := by
  have t : Pr Γ (ex (ex (witnesses x y w))) 0 := take a
  have k : Pr (ex (witnesses x y w) :: Γ.map (rename Fin.succ))
      (ex (witnesses x y w)) 0 := take List.mem_cons_self
  have r' : price (rename Fin.succ p) + 64 ≤ R := by rw [price,depth_rename]; exact r
  exact pad (t.exE (q:=p) (k.exE (q:=rename Fin.succ p) b (of_decide_eq_true rfl) r')
    (of_decide_eq_true rfl) r) (by omega)

private theorem partsOf {i j : Fin n} (a : support x y w i j ∈ Γ) :
    Parts Γ x y w i j := by
  have t : Pr Γ (andF (doubleton x x i) (andF (doubleton x y j) (doubleton i j w))) 0 :=
    take a
  have b := t.right (of_decide_eq_true rfl)
  exact ⟨pad (t.left (of_decide_eq_true rfl)) (by decide),
    b.left (of_decide_eq_true rfl), b.right (of_decide_eq_true rfl)⟩

theorem Env.components (h : Env Γ) (a : ordered x y w ∈ Γ) (b : ordered u v w ∈ Γ) :
    Pr Γ (andF (.eq x u) (.eq y v)) 472 := by
  let Δ := scope Γ x y w
  let Θ := scope Δ u.succ.succ v.succ.succ w.succ.succ
  have k : Env Θ := scopeEnv (scopeEnv h x y w) u.succ.succ v.succ.succ w.succ.succ
  have left : Parts Θ x.succ.succ.succ.succ y.succ.succ.succ.succ
      w.succ.succ.succ.succ 3 2 :=
    partsOf (scopeMem (Γ:=Δ) (p:=witnesses x y w) List.mem_cons_self
      u.succ.succ v.succ.succ w.succ.succ)
  have right : Parts Θ u.succ.succ.succ.succ v.succ.succ.succ.succ
      w.succ.succ.succ.succ 1 0 := partsOf List.mem_cons_self
  have out := (left.first right k).andI (left.second right k) (of_decide_eq_true rfl)
  have i : ordered u.succ.succ v.succ.succ w.succ.succ ∈ Δ := scopeMem b x y w
  refine openOrdered (d:=376) a ?_ (of_decide_eq_true rfl)
  exact openOrdered (d:=280) i out (of_decide_eq_true rfl)

theorem Env.injective (h : Env Γ) (a : ordered x y w ∈ Γ) (b : ordered u v w ∈ Γ) :
    Pr Γ (.eq x u) 496 ∧ Pr Γ (.eq y v) 496 :=
  ⟨(h.components a b).left (of_decide_eq_true rfl),
    (h.components a b).right (of_decide_eq_true rfl)⟩

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support
end
