import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMovesRead
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMovesDown
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionRooms
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionBoxes
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionListed
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedCompute

/-! # One signed computation for Collection and the cardinal test

The same pair of linked ranks serves the forward image calculation in
both deductions. The descent of the bijection test is independent of
the choice of ranks. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower LaverWA0 CodeInduction CodeInduction.ForcedFinish
open Force (T pad carry comp)
open Measure.Pinned.Signed.Calc (PointTransfer)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {Ω : List (HF.Formula 1)}

theorem WithScope.rooms (h : WithScope Ω) (paid : Payment Ω) : ReadyRooms Ω := by
  intro n Γ α e W M L S a D desc d go
  refine pad (h e a (d:=max d (11*T)+T) ?_) (by unfold T; omega)
  intro m Δ f i H U V s lift _
  have dt := carry i desc
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at dt
  refine withRooms (d:=d) (D:=f D) (comp e i) paid (a.map i) dt s (fun j => lift j) ?_
  intro k Θ g j X Y Z W₁ first second hc hd hs hx hy lc ld ls lx ly
  exact go (comp i j) (g H) (g U) (g V) X Y Z W₁ (s.map j) first second
    hc hd hs hx hy lc ld ls lx ly

theorem runOfPoints (r : PointTransfer) : Run := by
  intro n Γ H U V e s E F X Y Z W p q σ τ a sa live links
  exact (s.grow (show 10*T ≤ 12*T by decide)).computeFrom r E F X Y Z W p q σ τ a sa live links

theorem WithScope.images (h : WithScope Ω) (paid : Payment Ω) (r : PointTransfer) : Images Ω := by
  intro n Γ α e W M A S a D desc σ τ u kind live link
  exact Run.images (runOfPoints r) (h.rooms paid) e a desc σ τ u kind live link

theorem WithScope.signed (h : WithScope Ω) (paid : Payment Ω) (run : PointTransfer) : SignedAction Ω := by
  intro n Γ α e W M A S a D desc σ τ u kind live link
  exact Images.collection (h.images paid run) e a desc σ τ u kind live link

theorem graphAction (run : PointTransfer) (paid : Payment Ω) (h : WithScope Ω) : Action Ω := by
  refine (graphComparison paid (h.signed paid run) ?_).action paid
  intro n Γ α e W M A S a U u L V v
  exact listedFrom run paid h e a u v

theorem graphBijection (run : PointTransfer) (paid : Payment Ω) (h : WithScope Ω) :
    Checked.Card.Bijection Ω := by
  intro n Γ α e W M A S a p R x J k l vp pin r s t j fx nk ck nl cl yes
  exact Images.bijection (h.images paid run) paid h.boxes (downBij paid)
    e a vp pin r s t j fx nk ck nl cl yes

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
