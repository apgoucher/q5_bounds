import Q5Bounds.Q5.Lower.Frontend.CodeDecideForward
import Q5Bounds.Q5.Lower.Frontend.CodeDecideBackward

/-! # Numeral decisions from ground checks and their active children -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

private def left : HF.Formula 5 := .mem 0 1
private def right : HF.Formula 5 := orF (.mem 0 2) (.eq 0 2)

private theorem atName (σ : Fin 5 → Fin n) (A : Foundation.Data Γ w)
    (E : Extension Γ w y (σ 1)) (vt : Pf Γ (valid w t) 512)
    (xy : Pf Γ (eqAt w t (σ 2) y) 512) :
    Pf Γ (tr w t σ (andF (left.imp right) (right.imp left))) (H+13000) := by
  have a : Pf Γ (tr w t σ (left.imp right)) (H+2200) := by
    apply pad (belowI (d:=H+2000) (by decide +kernel) ?_) (by omega)
    intro m Δ f i p vp pt mem
    have v := carryValid i vt
    have eq := (A.map i).lowerEq v vp pt (carryEq i (A.symmetry vt xy))
    have l : Pf Δ (memAt (w.map f) p (f (σ 0)) (f (σ 1))) 512 := mem
    exact forward (A.map i) (E.map i) vp (pad eq (by decide)) l
  have b : Pf Γ (tr w t σ (right.imp left)) (H+2200) := by
    apply pad (belowI (d:=H+2100) (by decide +kernel) ?_) (by omega)
    intro m Δ f i p vp pt or'
    have eq := (A.map i).lowerEq (carryValid i vt) vp pt (carryEq i xy)
    have l : Pf Δ (either (w.map f) p (f (σ 0)) (f (σ 2))) 512 := or'
    exact backward (A.map i) (E.map i) vp (pad eq (by decide)) l
  exact pad (both A.order vt (by decide +kernel) (by decide +kernel) a b) (by decide)

private theorem succEq : successor (1 : Fin 4) 0 =
    .all (andF (left.imp right) (right.imp left)) := rfl

set_option maxHeartbeats 650000 in
theorem successorLaw : SuccLaw := by
  intro n Γ w t y σ A E vt xy
  rw [succEq]
  apply pad (forallI (u:=andF (left.imp right) (right.imp left)) (d:=H+13000)
    (by decide +kernel) ?_) (by omega)
  intro m Δ f i b _
  let τ : Fin 5 → Fin m := Fin.cases b (f ∘ σ)
  have e : Extension Δ (w.map f) (f y) (τ 1) := E.map i
  have a : Pf Δ (eqAt (w.map f) (f t) (τ 2) (f y)) 512 := carryEq i xy
  exact atName τ (A.map i) e (carryValid i vt) a

/-- The remaining obligations are all about the ground family of checks.
The successor argument uses only the atomic laws of the supplied site. -/
theorem decisionInput {Ω : List (HF.Formula 1)} (s : SiteInfo Ω)
    (h : Pf (Atoms.context Ω) family (2^247))
    (read : Decoder (scope Ω) site 0) (zero : Initial (scope Ω) site 0)
    (step : Next (scope Ω) site 0) :
    DecisionInput Ω :=
  input s h read (forceInd successorLaw (data s) zero step)

end Q5Bounds.Frontend.SetProof.Decide
end
