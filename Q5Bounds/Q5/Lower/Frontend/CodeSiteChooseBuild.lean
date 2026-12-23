import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseChain

/-! The final two pin slots and the test for membership in the upper carrier. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open GraphKit.Orders (relationF stepF dep_relation dep_step dep_triple)
open Decide PinBuild
open GroundRules (Rule Ready)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {s t X Y U v k g : Fin n} {Q : HF.Formula n}

open private Order.recordFits from Q5Bounds.Q5.Lower.Frontend.CodeOrderCompose

variable {h u q : Fin n}

def slots (f : Fin 19 → Fin n) (u q : Fin n) : Fin 21 → Fin n :=
  Fin.cases q (Fin.cases u f)

theorem Stage.valid (top : Stage Γ g b V)
    (a : Pf Γ (Pin.carrier D b) 48)
    (h : Pf Γ (stepF g b u u) (2^249)) :
    Pf Γ (.mem u D) (2^249+37) := by
  have u₀ := Order.introduce (top.history.andI h (Order.recordFits g b u u))
  exact ap (readCarrier a u).2 u₀

def target (f : Fin 19 → Fin n) := rename f (telescope 19 2 Four)

theorem targetDepth (f : Fin 19 → Fin n) : depth (target f) ≤ 430 := by
  have l := fourDepth
  rw [target,depth_rename,telescopeDepth]
  omega

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
