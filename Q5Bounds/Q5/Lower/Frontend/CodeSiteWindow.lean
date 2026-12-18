import Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowFunded
import Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowRoster

/-! # Choice at the funded site

The assignment extension uses only labels from the fixed family
stage. The descent induction is registered with the two least-index
rules, so the two selector checks work for every predicate list.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction CodeInduction.ForcedFinish
open Power.Recode
variable {Ω : List (HF.Formula 1)}

theorem roster : SuppliesRoster Ω := by
  intro n Γ α B δ K σ c J S U W M a e un
  have region := (Common.registered e a.stage.low un.data.high a.stage.order a.stage.below).1
  intro m d Δ f i
  exact region.roster (u:=S) a.coord a.upper a.stage.zero
    (fun k _ mem => (a.map k).below mem) (d:=d) i

theorem windows {ps : List (HF.Formula 5)} : WindowChecks (Funded.inputs ps) :=
  windowsWithRoster roster

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
end
