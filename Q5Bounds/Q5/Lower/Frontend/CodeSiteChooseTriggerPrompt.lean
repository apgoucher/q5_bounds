import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerLate

/-! Read the two intermediate limits of the retained graph. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit
open Force
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

variable {M V H B D η e w τ i p y a : Fin n}
open Decide PinBuild
variable {s t X Y U v k g : Fin n} {Q : HF.Formula n}

variable {δ r z τ' i' x' b' j k' l h : Fin n}
open GraphKit.Orders (limitStage)
open private anchorDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearing
open private Given Given.mk Given.split Given.left Given.right Given.pf
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
variable {u q : Fin n}

private theorem limits {j : Fin 8 → Fin n} (h : Pf Γ (rename j anchor) 0) :
    Pf Γ (rename (fun _ => j 3) limitStage) 512 ∧
    Pf Γ (rename (fun _ => j 5) limitStage) 512 := by
  have i := Given.mk h ((depth_rename j anchor).le.trans (anchorDepth.trans (by decide)))
  have u := Given.left (Given.split i)
  have k₁ := Given.left (Given.split u)
  have k₂ := Given.right (Given.split k₁)
  have k₃ := Given.right (Given.split k₂)
  have k₄ := Given.right (Given.split k₃)
  have k₅ := Given.right (Given.split k₄)
  have a := Given.left (Given.split k₃)
  have b := Given.left (Given.split k₅)
  rw [Premise.atIndex,Line.rename_comp] at a b
  exact ⟨pad (Given.pf (Given.right (Given.split a))) (by decide),
    pad (Given.pf (Given.right (Given.split b))) (by decide)⟩

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
