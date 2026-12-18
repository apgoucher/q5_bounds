import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexFirstLevel
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstPreorder

/-! # Assemble the initial ranks from the order and first-stage facts -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open Q5Bounds.Q5.Lower
open GraphKit (ambient)
open Hierarchy.FirstHead (bad)
open Stored (D)
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow

/-- The order height reserves the cost of localizing failure at the
first stage. The preorder and the equality instances are supplied there. -/
structure Pending : Prop where
  orders : FundedOrder
  noContainer : D tables (ambient ((bad 2).imp .bot) positioned) ceiling

theorem Pending.needs (r : Pending) : Needs :=
  ⟨existence,rankUnique.unique,allStagesBelow,Stored.grow firstLevel,aboveInitial r.orders.small,
    Stored.grow r.orders.small,strictGrowth,
    fixedOfLevel firstLevel,challenges (First.locate r.orders) r.noContainer⟩

theorem Pending.ranks (r : Pending) : Ranks := ranksOf r.needs

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
