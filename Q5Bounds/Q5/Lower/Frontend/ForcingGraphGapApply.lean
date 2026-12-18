import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRegistryTwo

/-! # Specialising a movement test at two edges of a fixed graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit
open SetArithmetic (rename two)
open Measure.Pinned (binary bothWays registered emptyTail emptyProof renBinary)
open Force (Pf K pad ap get carry)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n h d : Nat} {Γ : List (HF.Formula n)} {E x y u v k l b : Fin n}

open private Measure.Pinned.moveExact Measure.Pinned.capacity
  from Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRegistryTwo

theorem applyTwo {P : HF.Formula 2} (s : depth P ≤ 600)
    (law : Pf Γ (registered E (.move P)) h)
    (xy : Pf Γ (entry E x y) d) (uv : Pf Γ (entry E u v) d) :
    Pf Γ (bothWays P x u y v) (max h d + 100) := by
  have bound : depth (Clause.law (.move P)) ≤ 650 :=
    (Clause.depth_law _).trans (Nat.add_le_add_right (Nat.add_le_add_right s (5*2)) 40)
  rw [registered,Measure.Pinned.moveExact] at law
  rw [Measure.Pinned.moveExact] at bound
  have b := law.specialise u (Measure.Pinned.capacity (bound.trans (by decide)))
  have c := b.specialise x (Measure.Pinned.capacity (by simp only [depth] at bound ⊢; omega))
  have r := c.specialise v (Measure.Pinned.capacity (by simp only [depth] at bound ⊢; omega))
  have t := r.specialise y (Measure.Pinned.capacity (by simp only [depth] at bound ⊢; omega))
  simp only [bothWays,Line.rename_and,rename,renBinary] at t
  have pass : Pf Γ ((andF (entry E x y) (andF (entry E u v) emptyTail)).imp
      (bothWays P x u y v)) (h+8) := t
  have tail := uv.andI (emptyProof Γ) (of_decide_eq_true rfl)
  have inp := xy.andI tail (of_decide_eq_true rfl)
  exact pad (ap pass inp) (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
