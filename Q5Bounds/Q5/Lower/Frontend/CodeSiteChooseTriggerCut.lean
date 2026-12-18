import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTrigger

/-! # The mixed guard survives restriction

Recompute the row's rank against ρ in the opened frame. Since τ lies
strictly below ρ, this places the newly inserted row in the actual cut
of the mixed set.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
open Atoms.Equation (Unions)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open private Order.Compose.Joint.regularRow from Q5Bounds.Q5.Lower.Frontend.ForcingJointRank

theorem fireTailCut (laws : Joint.Ordinals.Inputs Γ) (pair : pairLaw n ∈ Γ) (un : Unions Γ)
    (K : CheckRank.Frame Γ τ T) (W : CheckRank.Frame Γ δ V)
    (lt : Pf Γ (.mem τ δ) 0) (ix : Pf Γ (.mem i τ) 0)
    (nx : Pf Γ (inLevelF x τ) 0) (na : Pf Γ (inLevelF a τ) 0)
    (np : Pf Γ (inLevelF p τ) 0) (h : Pf Γ (spec M V H B D η e) 0)
    (hp : Pf Γ (.mem p B) 0) (hy : Pf Γ (.mem y D) 0) (link : Pf Γ (entry e p y) 0)
    (later : Pf Γ (.mem η τ) 0) (src : Pf Γ (hasF y τ i x a) 0)
    (hist : Pf Γ (Order.history g δ) 0) (tp : Pf Γ (stepF g τ t p) 0)
    (ta : Pf Γ (stepF g τ t a) 0)
    (R : CheckRank.Frame Γ ρ U) (lr : Pf Γ (.mem τ ρ) 0)
    (cut : Pf Γ (cutF M ρ C) 0) :
    Pf Γ (fires g C τ t i x) (2^182) := by
  apply pad (d:=2^171+2^180) _ (by decide)
  refine withInserted laws pair un K W lt ix nx na np h hp hy link later src
    (Order.Compose.small (dep_fire ..)) ?_
  intro m Δ j ext b w union ib row live
  have low := Order.Compose.Joint.regularRow (R.map ext) (carry ext lr)
    (w:=w) (j:=j i) (y:=j x) (a:=b) ⟨row,of_decide_eq_true rfl⟩
    (carry ext ix) (Rank.carryIn ext nx) ib
  have v := ((Hit.mk cut (Order.Compose.small (dep_cut ..))).shiftCut ext).put
    (pad live (show 255 ≤ 2^148 by decide)) low
  have u := carry ext hist
  rw [renameHistory] at u
  rw [renFire]
  exact pad (fireGuard u (carry ext lt) (stepCarry ext tp) (stepCarry ext ta) union ib
    (contain v row)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
