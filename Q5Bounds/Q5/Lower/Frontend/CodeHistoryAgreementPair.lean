import Q5Bounds.Q5.Lower.Frontend.CodeAddSeedCompare
import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementPrepared

/-! # Decode the two components of a graph entry at the arithmetic rank

Reuse the small-rank arithmetic doubleton rules and the proof pattern
of CodeOrderDecode. The latter module uses a higher ambient rank.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddSeed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open private orLeft from Q5Bounds.Q5.Lower.Frontend.CodeAddSeedBase
open private scope scopeEnv scopeMem witnesses openOrdered partsOf
  from Q5Bounds.Q5.Lower.Frontend.CodeAddSeedCompare
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n}

theorem Env.leftMem (a : Env Γ) (t : Pf Γ (doubleton x y z) 48) :
    Pf Γ (.mem x z) 80 := by
  have hit : Pf Γ (andF ((HF.Formula.mem x z).imp (orF (.eq x x) (.eq x y)))
      ((orF (.eq x x) (.eq x y)).imp (.mem x z))) 50 :=
    (t.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap (hit.right (of_decide_eq_true rfl))
    (orLeft (a.refl x) (of_decide_eq_true rfl) (of_decide_eq_true rfl))) (by decide)

theorem Env.back (a : Env Γ) (b : Pf Γ (.eq x y) 0) (c : Pf Γ (.mem z y) 80) :
    Pf Γ (.mem z x) 81 := ap (a.mem (a.refl z) (a.symm b)) c

variable {s b t c : Fin n}

theorem Parts.graphFirst (a : Parts Γ x y w s b) (j : Parts Γ u v w t c)
    (h : Env Γ) : Pf Γ (.eq x u) 160 := by
  have tw := doubletonOut a.outer (h.leftMem j.outer)
  have xs := h.leftMem a.singleton
  have xb := h.leftMem a.both
  have x₁ : Pf (.eq t s :: Γ) (.mem x t) 81 :=
    (h.push _).back (get List.mem_cons_self) (extra _ xs)
  have x₂ : Pf (.eq t b :: Γ) (.mem x t) 81 :=
    (h.push _).back (get List.mem_cons_self) (extra _ xb)
  have xt := orCases tw x₁ x₂ (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (singletonOut j.singleton xt) (by decide)

theorem Parts.graphUnion (a : Parts Γ x y w s b) (j : Parts Γ u v w t c)
    (h : Env Γ) : Pf Γ (orF (.eq y u) (.eq y v)) 160 := by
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

theorem Parts.graphSecond (a : Parts Γ x y w s b) (j : Parts Γ u v w t c)
    (h : Env Γ) : Pf Γ (.eq y v) 256 := by
  have yu := a.graphUnion j h
  have vx := j.graphUnion a h
  let Δ := HF.Formula.eq y u :: Γ
  have yx := (h.push (.eq y u)).trans (get (d:=0) List.mem_cons_self)
    (extra _ (j.graphFirst a h))
  have x₁ : Pf (.eq v x :: Δ) (.eq y v) 176 :=
    (h.push _ |>.push _).trans (extra _ yx) ((h.push _ |>.push _).symm
      (get (d:=0) List.mem_cons_self))
  have x₂ : Pf (.eq v y :: Δ) (.eq y v) 5 :=
    (h.push _ |>.push _).symm (get (d:=0) List.mem_cons_self)
  have r := orCases (extra _ vx) x₁ x₂ (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (orCases yu r (get (d:=0) List.mem_cons_self)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem Env.graphComponents (h : Env Γ) (a : Pf Γ (ordered x y w) 24) (b : Pf Γ (ordered u v w) 24) :
    Pf Γ (andF (.eq x u) (.eq y v)) 472 := by
  let Δ := scope Γ x y w
  let Θ := scope Δ u.succ.succ v.succ.succ w.succ.succ
  have k : Env Θ := scopeEnv (scopeEnv h x y w) u.succ.succ v.succ.succ w.succ.succ
  have left : Parts Θ x.succ.succ.succ.succ y.succ.succ.succ.succ
      w.succ.succ.succ.succ 3 2 :=
    partsOf (scopeMem (Γ:=Δ) (p:=witnesses x y w) List.mem_cons_self
      u.succ.succ v.succ.succ w.succ.succ)
  have right : Parts Θ u.succ.succ.succ.succ v.succ.succ.succ.succ
      w.succ.succ.succ.succ 1 0 := partsOf List.mem_cons_self
  have out := (left.graphFirst right k).andI (left.graphSecond right k) (of_decide_eq_true rfl)
  have i : Pf Δ (ordered u.succ.succ v.succ.succ w.succ.succ) 24 := AddSeed.raise _ (AddSeed.raise _ b)
  refine openOrdered (d:=376) a ?_ (of_decide_eq_true rfl) (by decide)
  exact openOrdered (d:=280) i out (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.AddSeed
end
