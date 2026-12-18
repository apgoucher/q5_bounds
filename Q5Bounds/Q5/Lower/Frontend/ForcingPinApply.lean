import Q5Bounds.Q5.Lower.Frontend.ForcingPinApplyBlock
import Q5Bounds.Q5.Lower.Frontend.ForcingRetainedSetup

/-! # A four-witness allocation for both mixed conditions and the check name -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open Pin (P)
open GraphKit.Orders (cutF)
open Q5Bounds.Frontend.SetProof.Order
open private Given Given.mk Given.pf Given.left Given.right
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
namespace Five

variable {Ω Δ : List (HF.Formula 1)} {G : HF.Formula 1}

theorem remainingOf {Γ : List (HF.Formula 23)} (a : Pf Γ block 0) :
    Remaining Γ (shiftSlots 19 4) 3 2 1 0 := by
  have u := Given.mk a (blockDepth.trans (by decide))
  unfold block at u
  have b := Given.right u
  have c := Given.right b
  have d := Given.right c
  have e := Given.right d
  have g := Given.right e
  have j := Given.right g
  have h := Saved.lawsDepth.trans (by decide : 120 ≤ 560)
  have first : Saved.At Γ middleSlots Saved.laws 256 :=
    ⟨pad (Given.pf (Given.left j)) (by decide),h⟩
  have last : Saved.At Γ lastSlots Saved.laws 256 :=
    ⟨pad (Given.pf (Given.right j)) (by decide),h⟩
  exact ⟨Saved.rules (f:=middleSlots) first,Saved.rules (f:=lastSlots) last,
    pad (Given.pf (Given.left u)) (by decide),pad (Given.pf (Given.left b)) (by decide),
    pad (Given.pf (Given.left c)) (by decide),pad (Given.pf (Given.left d)) (by decide),
    pad (Given.pf (Given.left e)) (by decide),pad (Given.pf (Given.left g)) (by decide)⟩

theorem remaining : Remaining (scope (k:=4) Ω block) (shiftSlots 19 4) 3 2 1 0 :=
  remainingOf (get List.mem_cons_self)

/-- No local witness callback is needed after proving this single allocation. -/
def planOfBlock {h : Nat} (graph : closedAtInput Critical.graph ∈ Ω)
    (allocation : Pf (context (setupTheory Ω)) (telescope 19 4 block) h)
    (height : h ≤ 2^253-3298)
    (stages : Prepared.Stages Δ G)
    (sm : ∀ s ∈ Δ, depth s ≤ 2^246)
    (prove : ∀ s ∈ Δ, Pf (expanded (setupTheory Ω)) (atHead s) (floorHeight-630)) :
    SitePlan (setupTheory Ω) :=
  setupPlan (k:=4) (u:=block) (d:=3) (q:=2) (N:=1) (z:=0)
    graph allocation blockPrice (by unfold P; omega)
    (fun _ _ _ _ => remaining) stages sm prove

end Five

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
