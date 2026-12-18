import Q5Bounds.Q5.Lower.Frontend.CodeInitialRegularMove

/-! # The critical point bounds values of a transported partial function

A value below the image ordinal gives a possibly different value below
the source ordinal. Transporting its graph entry forwards identifies the
two values by functionality on the image side.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf K get ap pad extend carry)
open Measure.Pinned (registered binary image emptyTail emptyProof renBinary bothWays)
open GraphKit.Premise (atIndex)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (Hit Goal done small)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E x y z u v w κ l W R U i a b r t : Fin n}
  {P : HF.Formula 3} {p q : HF.Formula n}

namespace Regular

private theorem point (s : Regular Γ E R κ l)
    (ar : Pf Γ (entry E a b) 0) (pt : Pf Γ (entry E x x) (2^238))
    (func : Pf Γ (functional b) (2^238+122))
    (hi : Pf Γ (.mem i l) 0) (val : Pf Γ (entry b x i) 0) :
    Pf Γ (.mem i κ) (2^238+300) := by
  have r := s.pullValue ar pt hi val
  let P := andF (.mem 0 κ.succ) (entry a.succ x.succ 0)
  let Δ := P :: Γ.map (rename Fin.succ)
  let e := Order.added P Γ
  let q := HF.Formula.mem 0 κ.succ
  have j : Force.extend Fin.succ Γ (q :: Δ) := fun _ h => .tail _ (e _ h)
  have child := (s.map j).sameValue (a:=a.succ) (b:=b.succ) (x:=x.succ) (z:=0) (i:=i.succ)
    (carry j ar) (carry j pt) (carry j func) (carry j val)
    (get List.mem_cons_self) (Order.extra q r.opened.right.pf)
  have out : Pf Δ (.mem i.succ κ.succ) (2^238+173) :=
    (r.opened.left.pf.cut child).enlarge (of_decide_eq_true rfl) (by decide)
  exact pad (r.elim (p:=.mem i κ) (done out) (of_decide_eq_true rfl)) (by decide)

private def confined (E U : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 U.succ) (entry E.succ 0 0))

private theorem bound (s : Regular Γ E R κ l)
    (ar : Pf Γ (entry E a b) 0) (ds : Pf Γ (confined E U) 48)
    (func : Pf Γ (functional b) (2^238+122)) :
    Pf Γ (rename (three b U l) Orders.boundF) (2^238+400) := by
  let g : Fin n → Fin (n+2) := Fin.succ ∘ Fin.succ
  let Δ := entry (g b) 1 0 :: HF.Formula.mem 0 (g l) :: HF.Formula.mem 1 (g U) ::
    (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have j : Force.extend g Γ Δ := fun _ h =>
    .tail _ (.tail _ (.tail _ ((Force.comp (Order.Compose.up Γ) (Order.Compose.up _)) _ h)))
  have intro : Pf Δ (.mem 1 (g U)) 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have fi : Pf Δ ((HF.Formula.mem 1 (g U)).imp (entry (g E) 1 1)) 50 :=
    ((carry j ds).allE 1).enlarge (of_decide_eq_true rfl) le_rfl
  have p := (s.map j).point (a:=g a) (b:=g b) (x:=1) (i:=0) (carry j ar)
    (pad (ap fi intro) (by decide)) (carry j func)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have goal := (done s.critical).leftRight (done p).imp.imp.imp.all.all
  refine pad ?_ (show 2^238+350 ≤ 2^238+400 by decide)
  refine Goal.witness (d:=2^238+338) κ ?_ (of_decide_eq_true rfl)
  exact goal

/-- Once a bad function lies in the graph domain its image contradicts
    its own failure-of-boundedness clause. -/
theorem refuteImage (s : Regular Γ E R κ l)
    (ar : Pf Γ (entry E a b) 0) (pt : Pf Γ (entry E U U) 24)
    (ds : Pf Γ (.all (.imp (.mem 0 U.succ) (entry E.succ 0 0))) 48)
    (fail : Pf Γ (rename (three a U κ) Orders.badF) 24) :
    Pf Γ .bot (2^238+401) := by
  have moved := s.moveBad ar pt fail
  exact ap moved.right.pf (s.bound ar ds moved.left.pf)

end Regular
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end

