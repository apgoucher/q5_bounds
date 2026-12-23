import Q5Bounds.Q5.Lower.Frontend.ForcingPinBuildRaw

/-! Read the first stage from the anchor and transport carrier membership. -/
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

open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open GraphKit.Orders (cutF dep_cut regularF dep_relation carrierF relationF stepF)
open private Order.spec from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderRead
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private anchorDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearing
open private Pin.reg from Q5Bounds.Q5.Lower.Frontend.ForcingBearingStep

namespace PinBuild
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {t p a b u B L s : Fin n}

theorem firstData {j : Fin 8 → Fin n} (h : Pf Γ (rename j anchor) 0) :
    Pf Γ (regularF (j 1)) 512 ∧ Pf Γ (level (j 1) (j 7)) 512 := by
  have b := Given.mk h ((depth_rename j anchor).le.trans (anchorDepth.trans (by decide)))
  have g := Given.left (Given.split b)
  have k := Given.left (Given.split (Given.left (Given.split g)))
  have t := Given.right (Given.split g)
  have u := Given.right (Given.split t)
  have w := Given.right (Given.split u)
  have z := Given.pf (Given.left (Given.split (Given.left (Given.split w))))
  rw [Line.rename_comp,SetArithmetic.two_map] at z
  exact ⟨Pin.reg k (by decide),pad z (by decide)⟩

theorem carryCarrier (i : Force.extend f Γ Δ) (v : Pf Γ (Pin.carrier B s) 48) :
    Pf Δ (Pin.carrier (f B) (f s)) 48 := by
  have k := carry i v
  rw [Pin.carrier,Line.rename_comp,SetArithmetic.two_map] at k
  exact k

end PinBuild

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
