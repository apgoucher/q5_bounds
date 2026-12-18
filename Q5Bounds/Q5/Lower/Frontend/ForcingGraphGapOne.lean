import Q5Bounds.Q5.Lower.Frontend.ForcingGraphAssembleSet
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRegistryTwo
import Q5Bounds.Q5.Lower.Frontend.CodeComposeLevel

/-! # Reading the stage and witness clauses at their actual arguments -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit
open Force (Pf K get ap pad extend carry)
open Measure.Pinned (registered binary image ready emptyTail emptyProof renBinary bothWays)
open Source.Forcing.Realize (dcStage)
open Source.Forcing.Realize.Critical (stageDepth)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E x y z u v w κ l W R L : Fin n}
  {P : HF.Formula 1} {p q : HF.Formula n}

open private Clause.keep Clause.slot Clause.moveLaw
  from Q5Bounds.Q5.Lower.GraphClauses
open private Measure.Pinned.reflectExact
  from Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRegistryTwo

theorem fitsGap (h : depth p ≤ 1000) : price p + 64 ≤ K := by unfold K price; omega
theorem capGap (h : depth p ≤ 1000) : price p ≤ K := by unfold K price; omega

private theorem oneShape (P : HF.Formula 1) :
    Clause.law (.move P) =
      .all (.all (.imp (andF (entry 2 1 0) emptyTail)
        (andF ((Premise.atIndex P 1).imp (Premise.atIndex P 0))
          ((Premise.atIndex P 0).imp (Premise.atIndex P 1))))) := by
  have a : Clause.keep (k:=2) 1 ∘ Clause.slot (k:=1) 1 = fun _ => (1 : Fin 3) :=
    funext (Fin.cases rfl fun i => i.elim0)
  have b : Clause.slot (k:=2) 1 = fun _ => (0 : Fin 3) :=
    funext (Fin.cases rfl fun i => i.elim0)
  simp only [Clause.law,Clause.moveLaw,a,b]
  rfl

theorem renIndex (f : Fin n → Fin m) (P : HF.Formula 1) (x : Fin n) :
    rename f (Premise.atIndex P x) = Premise.atIndex P (f x) := by
  rw [Premise.atIndex,Line.rename_comp]
  rfl

theorem applyOne (s : depth P ≤ 600) (law : Pf Γ (registered E (.move P)) h)
    (xy : Pf Γ (entry E x y) d) (px : Pf Γ (Premise.atIndex P x) k) :
    Pf Γ (Premise.atIndex P y) (max (max h d) k + 64) := by
  have r : depth (Clause.law (.move P)) ≤ 645 :=
    (Clause.depth_law _).trans (Nat.add_le_add_right (Nat.add_le_add_right s (5*1)) 40)
  rw [registered,oneShape] at law
  rw [oneShape] at r
  have a := law.specialise x (capGap (r.trans (by decide)))
  have b := a.specialise y (capGap (by simp only [depth] at r ⊢; omega))
  simp only [Line.rename_and,rename,renIndex] at b
  have c : Pf Γ ((andF (entry E x y) emptyTail).imp
      (andF ((Premise.atIndex P x).imp (Premise.atIndex P y))
        ((Premise.atIndex P y).imp (Premise.atIndex P x)))) (h+4) := b
  have i := xy.andI (emptyProof Γ) (of_decide_eq_true rfl)
  have j := (ap c i).left (capGap (by
    simp only [depth_and,depth,Premise.atIndex,depth_rename]; omega))
  exact pad (ap j px) (by omega)

theorem pullOne {Q : HF.Formula 2} (sm : depth Q ≤ 600)
    (law : Pf Γ (registered E (.reflect Q)) h)
    (dom : Pf Γ (image E u) d) (hx : Pf Γ (binary Q x u) k) :
    Pf Γ (ex (ready Q E.succ 0 u.succ)) (max (max h d) k+48) := by
  have s : depth (Clause.law (.reflect Q)) ≤ 645 :=
    (Clause.depth_law _).trans (Nat.add_le_add_right (Nat.add_le_add_right sm (5*1)) 40)
  rw [registered,Measure.Pinned.reflectExact] at law
  rw [Measure.Pinned.reflectExact] at s
  have b := law.specialise u (capGap (s.trans (by decide)))
  simp only [Line.rename_ex,Line.rename_and,Measure.Pinned.ready,rename,renBinary] at b
  have a : Pf Γ ((andF (image E u) emptyTail).imp
      ((ex (binary Q 0 u.succ)).imp (ex (ready Q E.succ 0 u.succ)))) (h+2) := b
  have old : Pf Γ (ex (binary Q 0 u.succ)) (k+12) := by
    refine Deriv.exI x ?_ (capGap (by simp only [depth_ex,binary,depth_rename]; omega))
    rw [renBinary]
    exact hx
  have pre := dom.andI (emptyProof Γ) (of_decide_eq_true rfl)
  exact pad (ap (ap a pre) old) (by omega)

theorem ordinalStep (st : Pf Γ (Premise.atIndex dcStage z) d)
    (yz : Pf Γ (.mem y z) h) (xy : Pf Γ (.mem x y) k) :
    Pf Γ (.mem x z) (max (max d h) k + 128) := by
  have sz : depth (Premise.atIndex dcStage z) ≤ 580 :=
    (depth_rename ..).le.trans stageDepth
  simp only [Premise.atIndex,dcStage,Orders.both,stage,Line.rename_and] at st sz
  have a := st.left (capGap (sz.trans (by decide)))
  rw [depth_and] at sz
  have b := a.left (capGap (by omega))
  rw [depth_and] at sz
  have c := b.left (capGap (by omega))
  have v : Pf Γ (Q5Bounds.Theory.ordinalFormula z) (d+72) := c
  exact pad (Order.Compose.trans v yz xy) (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
