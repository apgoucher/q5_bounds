import Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueBase
import Q5Bounds.Q5.Lower.Frontend.CodeNumericNames
import Q5Bounds.Q5.Lower.Frontend.CodeNumericLogic

/-! # Forcing the four closed equality laws

Each implication may select a different stronger condition. Descend the
earlier equalities before applying transitivity or membership substitution.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open GroundMatrix.Terms
open Force
variable {n d h : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}

open Atoms.EqLogic (eqAt carryEq)
open Decide (belowI forallI)

theorem refl (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) T) :
    Pf Γ (tr w p Fin.elim0 Order.eqRefl) (T+7) := by
  unfold Order.eqRefl
  refine forallI (d:=T+1) (of_decide_eq_true rfl) ?_
  intro m Δ f i x _
  exact ap ((A.map i).here.refl (f p) x) (carryValid i vp)

theorem symm (A : Foundation.Data Γ w) (p : Fin n) :
    Pf Γ (tr w p Fin.elim0 Order.eqSymm) (T+22) := by
  unfold Order.eqSymm
  refine forallI (d:=T+16) (of_decide_eq_true rfl) ?_
  intro m Δ f i x _
  refine forallI (d:=T+10) (of_decide_eq_true rfl) ?_
  intro k Θ g j y _
  refine belowI (d:=T) (of_decide_eq_true rfl) ?_
  intro l Λ z s q v _ a
  exact (((A.map i).map j).map s).symmetry (x:=z (g x)) (y:=z y) v a

private theorem transAt (A : Foundation.Data Γ w) (p : Fin n) (σ : Fin 3 → Fin n) :
    Pf Γ (tr w p σ (.imp (.eq 2 1) (.imp (.eq 1 0) (.eq 2 0)))) (T+26) := by
  refine belowI (d:=T+16) (of_decide_eq_true rfl) ?_
  intro m Δ f i q v _ a
  refine belowI (d:=T+6) (of_decide_eq_true rfl) ?_
  intro k Θ g j t u e b
  have A' := (A.map i).map j
  have l : Pf Δ (eqAt (w.map f) q (f (σ 2)) (f (σ 1))) 512 := a
  have r := Foundation.descendEq A' (carryValid j v) u e (carryEq j l)
  exact Foundation.combineEq (z:=g (f (σ 0))) A' u r b

theorem trans (A : Foundation.Data Γ w) (p : Fin n) :
    Pf Γ (tr w p Fin.elim0 Order.eqTrans) (T+44) := by
  unfold Order.eqTrans
  refine forallI (d:=T+38) (of_decide_eq_true rfl) ?_
  intro m Δ f i x _
  refine forallI (d:=T+32) (of_decide_eq_true rfl) ?_
  intro k Θ g j y _
  refine forallI (d:=T+26) (of_decide_eq_true rfl) ?_
  intro l Λ z s t _
  exact transAt (((A.map i).map j).map s) _ _

private theorem memAtKey (A : Foundation.Data Γ w) (p : Fin n) (σ : Fin 4 → Fin n) :
    Pf Γ (tr w p σ (.imp (.eq 3 2) (.imp (.eq 1 0) (.imp (.mem 3 1) (.mem 2 0)))))
      (T+688) := by
  refine belowI (d:=T+678) (of_decide_eq_true rfl) ?_
  intro m Δ f i q v _ a
  refine belowI (d:=T+668) (of_decide_eq_true rfl) ?_
  intro k Θ g j t u e b
  have A' := (A.map i).map j
  have l : Pf Δ (eqAt (w.map f) q (f (σ 3)) (f (σ 2))) 512 := a
  have r := Foundation.descendEq A' (carryValid j v) u e (carryEq j l)
  have b' : Pf Θ (eqAt ((w.map f).map g) t (g (f (σ 1))) (g (f (σ 0)))) 512 := b
  refine belowI (d:=T+658) (of_decide_eq_true rfl) ?_
  intro l' Λ z s y h' m' c
  have D := A'.map s
  have xy := D.lowerEq (carryValid s u) h' m' (carryEq s r)
  have zt := Foundation.descendEq D (carryValid s u) h' m' (carryEq s b')
  exact pad (Decide.transport D h' xy zt c) (by decide)

theorem mem (A : Foundation.Data Γ w) (p : Fin n) :
    Pf Γ (tr w p Fin.elim0 Order.eqMem) (T+712) := by
  unfold Order.eqMem
  refine forallI (d:=T+706) (of_decide_eq_true rfl) ?_
  intro m Δ f i x _
  refine forallI (d:=T+700) (of_decide_eq_true rfl) ?_
  intro k Θ g j y _
  refine forallI (d:=T+694) (of_decide_eq_true rfl) ?_
  intro l Λ z s t _
  refine forallI (d:=T+688) (of_decide_eq_true rfl) ?_
  intro r Ξ b c u _
  exact memAtKey ((((A.map i).map j).map s).map c) _ _

end Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique
end
