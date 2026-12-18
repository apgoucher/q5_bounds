import Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoin
import Q5Bounds.Q5.Lower.Frontend.CodeEquationUnion

/-! # Adjoining a single entry using Pairing and Union -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K ap get pad carry comp)
open Order.Compose (Hit Goal done sub)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {g h p t a b x y z : Fin n}

open Atoms.Equation (joinIn join Unions joinIntro makeSet openOne)
open private Order.orLeft Order.orRight from Q5Bounds.Q5.Lower.Frontend.CodeOrderDoubleton

variable {S T v : Fin n}

private theorem extract (E : Order.EqEnv Γ) (single : Pf Γ (doubleton p p S) 48)
    (both : Pf Γ (doubleton g S T) 48)
    (inside : Pf Γ (.mem v T) 24) (m : Pf Γ (.mem t v) 24) :
    Pf Γ (orF (.mem t g) (.eq t p)) 160 := by
  have l : Pf (.eq v g :: Γ) (orF (.mem t g) (.eq t p)) 97 :=
    Order.orLeft ((E.push _).move (get List.mem_cons_self)
      (pad (Order.extra _ m) (by decide))) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have u : Pf (.eq v S :: Γ) (.mem t S) 81 :=
    (E.push _).move (get List.mem_cons_self) (pad (Order.extra _ m) (by decide))
  have r : Pf (.eq v S :: Γ) (orF (.mem t g) (.eq t p)) 122 :=
    Order.orRight (Order.singletonOut (Order.extra _ single) u)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (Order.orCases (Order.doubletonOut both inside) l r (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

private theorem fromUnion (E : Order.EqEnv Γ) (single : Pf Γ (doubleton p p S) 48)
    (both : Pf Γ (doubleton g S T) 48) (un : Pf Γ (join T h) 0)
    (m : Pf Γ (.mem t h) 0) : Pf Γ (orF (.mem t g) (.eq t p)) 208 := by
  have a : Pf Γ (andF ((HF.Formula.mem t h).imp (joinIn T t))
      ((joinIn T t).imp (.mem t h))) 2 :=
    (un.allE t).enlarge (of_decide_eq_true rfl) le_rfl
  have b := ap (a.left (of_decide_eq_true rfl)) m
  refine openOne (e:=160) b (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ i s
  exact extract (v:=0) (g:=g.succ) (p:=p.succ) (t:=t.succ) (S:=S.succ) (T:=T.succ)
    (E.map i) (carry i single) (carry i both)
    (s.left (of_decide_eq_true rfl)) (s.right (of_decide_eq_true rfl))

private theorem toUnion (E : Order.EqEnv Γ) (single : Pf Γ (doubleton p p S) 48)
    (both : Pf Γ (doubleton g S T) 48) (un : Pf Γ (join T h) 0)
    (w : Pf Γ (orF (.mem t g) (.eq t p)) 0) : Pf Γ (.mem t h) 160 := by
  have l : Pf (.mem t g :: Γ) (.mem t h) 117 :=
    joinIntro (Order.extra _ un) (Order.extra _ (E.leftMem both)) (get (d:=0) List.mem_cons_self)
  have n := joinIntro un (E.rightMem both) (E.leftMem single)
  have r : Pf (.eq t p :: Γ) (.mem t h) 118 :=
    ap ((E.push _).mem ((E.push _).symm (get (d:=0) List.mem_cons_self))
      ((E.push _).refl h)) (Order.extra _ n)
  exact pad (Order.orCases w l r (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

theorem adjoinOfUnion (E : Order.EqEnv Γ) (single : Pf Γ (doubleton p p S) 0)
    (both : Pf Γ (doubleton g S T) 0) (un : Pf Γ (join T h) 0) :
    Pf Γ (adjoin g p h) 300 := by
  have i := Order.added (.mem 0 h.succ) Γ
  have j := Order.added (orF (.mem 0 g.succ) (.eq 0 p.succ)) Γ
  have l := fromUnion (g:=g.succ) (p:=p.succ) (S:=S.succ) (T:=T.succ)
    (h:=h.succ) (t:=0) (E.map i) (pad (carry i single) (by decide))
    (pad (carry i both) (by decide)) (carry i un) (get List.mem_cons_self)
  have r := toUnion (g:=g.succ) (p:=p.succ) (S:=S.succ) (T:=T.succ)
    (h:=h.succ) (t:=0) (E.map j) (pad (carry j single) (by decide))
    (pad (carry j both) (by decide)) (carry j un) (get List.mem_cons_self)
  have step : Goal Γ (adjoin g p h) 238 := ((done l).imp.leftRight (done r).imp).all
  exact pad (step (of_decide_eq_true rfl)) (by decide)

/-- The witnesses are {p}, {g,{p}}, and the union of the latter. -/
theorem adjoinExists (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (union : Unions Γ) (g p : Fin n) : Pf Γ (ex (adjoin g.succ p.succ 0)) 600 := by
  refine pad (openOne (q:=ex (adjoin g.succ p.succ 0)) (e:=480) (makeSet pair p p)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ i s
  change Pf Δ (ex (adjoin g.succ.succ p.succ.succ 0)) 480
  refine pad (openOne (q:=ex (adjoin g.succ.succ p.succ.succ 0)) (e:=390)
    (makeSet (i _ pair) g.succ 0) (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by decide)
  intro Λ j b
  change Pf Λ (ex (adjoin g.succ.succ.succ p.succ.succ.succ 0)) 390
  refine pad (openOne (q:=ex (adjoin g.succ.succ.succ p.succ.succ.succ 0)) (e:=312)
    ((union.map (comp i j)).give 0) (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ k u
  have r := adjoinOfUnion (S:=2) (T:=1) (h:=0) (g:=g.succ.succ.succ) (p:=p.succ.succ.succ)
    (E.map (comp i (comp j k))) (carry (comp j k) s) (carry k b) u
  exact r.exFresh (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Decide.Graph
end
