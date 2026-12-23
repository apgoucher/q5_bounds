import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginJoint
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupported
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseUp

/-! Compare the retained head with a later coordinate. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit
open Force (Pf get pad ap)
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF)
variable {X h u q : Fin n}

open private Five.fixedLow from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
open private Decide.NameChild.existsLevel from Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel

theorem headSub (cut : Pf Γ (cutF q η u) 0) : Pf Γ (sub u q) 256 := by
  have a := (Hit.mk cut (Order.Compose.small (dep_cut ..))).fresh.left.start.left
  exact pad ((done a.pf).imp.all (of_decide_eq_true rfl)) (by decide)

private theorem belowAt (k : Ground Γ) (hist : Pf Γ (Order.history g δ) 0)
    (lt : Pf Γ (.mem τ δ) 0) (co : Pf Γ (coordinateF τ) 0)
    (later : Pf Γ (.mem η τ) 0) (nu : Pf Γ (inLevelF u η) 203)
    (sub₀ : Pf Γ (sub u q) 256) (cut : Hit Γ (cutF q τ a) 24)
    (r : Pf Γ (tripleF g τ t a) 24) : Pf Γ (stepF g τ t u) (2^121) := by
  have s : Pf Γ (stepF g τ t a) 64 := pad ((Joint.historyRow hist lt t a).left.ap r).pf
    (by decide)
  have o := ordOfReg (regularAt co)
  have rank := Order.Compose.mono k o (Decide.NameChild.existsLevel (unpack s).left.pf) later nu
  have c := Five.fixedLow k (pad o (by decide)) rank
  let R := cutF u τ u
  have l := Joint.cutSub (extra R sub₀)
    (a:=u) ⟨get List.mem_cons_self,Order.Compose.small (dep_cut ..)⟩ (cut.under R)
  have v := Joint.shrink (extra R s) l (pad (extra R rank) (by decide))
  exact pad (v.inlineProof c) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end

