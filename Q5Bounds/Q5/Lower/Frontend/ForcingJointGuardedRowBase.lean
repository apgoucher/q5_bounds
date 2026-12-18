import Q5Bounds.Choice.TermCut
import Q5Bounds.Q5.Lower.Frontend.ForcingJointUnionSupport

/-! # A common refinement refines the union of two guards

Every firing of the union uses an old row. The firing passes to the
common refinement along the corresponding original step. Uniqueness
is an assertion about the common refinement alone.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.GuardRow
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (inLevelF dep_in regularF coordinateF stepF cutF dep_step dep_con)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice.SetForcing.Term (unionF rowF consistentF)
open Q5Bounds.Frontend.SetProof.Decide
open Atoms.Equation (join Unions makeSet)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s u v r g p i τ δ T V : Fin n} {f : Fin n → Fin m} {Q : HF.Formula n}

theorem covered (h : Pf Γ (unionF x y z) 0) : Pf Γ (cover x y z) 256 := by
  have u := (Hit.mk h (of_decide_eq_true rfl)).fresh.left
  exact pad ((done u.pf).all (of_decide_eq_true rfl)) (by decide)

theorem joined (cv : Pf Γ (cover x y z) 256)
    (l : Pf Γ (sub x z) 123) (r : Pf Γ (sub y z) 123) :
    Pf Γ (unionF x y z) 300 := by
  let P := orF (.mem 0 x.succ) (.mem 0 y.succ)
  let A := HF.Formula.mem 0 x.succ
  let B := HF.Formula.mem 0 y.succ
  have u := (Hit.mk cv (of_decide_eq_true rfl)).fresh
  have i := ((Hit.mk l (of_decide_eq_true rfl)).fresh.under P).under A
  have j := ((Hit.mk r (of_decide_eq_true rfl)).fresh.under P).under B
  have k : Hit (P :: Γ.map (rename Fin.succ)) P 0 :=
    ⟨get List.mem_cons_self,of_decide_eq_true rfl⟩
  have a := Decide.Graph.casesOr k (R:=.mem 0 z.succ) (of_decide_eq_true rfl)
    (i.ap (get (d:=0) List.mem_cons_self)).pf (j.ap (get (d:=0) List.mem_cons_self)).pf
  exact pad (((done u.pf).leftRight (done a).imp).all (of_decide_eq_true rfl)) (by decide)

private theorem sendsOf (h : Pf Γ (consistentF g v x t r) 80) :
    Sends Γ g t r x v H := by
  intro m Δ f j i u k
  have l := carry j h
  rw [renCons] at l
  exact pad (retain l k) (by decide)

open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest

private theorem keep (h : Pf Γ (consistentF g v x t r) 80)
    (z₀ : Sends Γ g t r z v (H+136)) :
    Pf Γ (consistentF g v z t r) (2^169) := by
  have j := (Hit.mk h (small (dep_con ..))).fresh.fresh
  let P := Q5Bounds.Choice.SetForcing.Term.fireF g.succ.succ z.succ.succ t.succ.succ r.succ.succ 1 0
  have u := z₀ (Force.comp (Force.comp (up Γ) (up _)) (push _ P))
    1 0 (get List.mem_cons_self)
  exact pad (((done j.left.pf).leftRight (done u).imp).all.all
    (small (dep_con g v z t r))) (by decide)

theorem below (cv : Pf Γ (cover x y z) 256) (iz : Pf Γ (inLevelF z s) 0)
    (l : Pf Γ (stepF g s v x) 0) (r : Pf Γ (stepF g s v y) 0) :
    Pf Γ (stepF g s v z) (2^170) := by
  apply pad (d:=2^169+86) _ (by decide)
  refine build (d:=2^169) (pad (unpack l).left.pf (by decide)) (pad iz (by decide))
    (pad (unpack l).right.right.left.pf (by decide)) ?_
  intro m Δ f j t u lt coord act
  have a := evalAt (stepCarry j l) lt coord act
  have b := evalAt (stepCarry j r) lt coord act
  exact keep a (Sends.union (x:=f x) (y:=f y) (carry j cv) (sendsOf a) (sendsOf b))

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.GuardRow
end
