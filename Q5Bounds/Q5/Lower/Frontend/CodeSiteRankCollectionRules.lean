import Q5Bounds.Q5.Lower.Frontend.CodeGroundList
import Q5Bounds.Q5.Lower.Frontend.ForcingCrossAtoms
import Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyTableEdge
import Q5Bounds.Q5.Lower.GraphAtomic
import Q5Bounds.Q5.Lower.Frontend.RealizeTests

/-! # Ground instances for the old and final forcing tests -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0
open GraphKit (depth)
open GraphKit.Orders (carrierF edgeF)
open GroundRules (Rule)
open Q5Bounds.Choice.SetForcing (atomic)
open Q5Bounds.DoughertyJech.Embeddings.Relations (Basic)
open private GraphKit.Table.testF from Q5Bounds.Q5.Lower.GraphTable

namespace Paid

open Order.Compose.Joint.Ordinals.Literal (J boundJ)

def compare : Rule := Rule.induct J (by decide) (boundJ.trans (by decide))
def power : Rule :=
  ⟨0,Hierarchy.FirstHead.powerLaw,by decide,by decide,
    32768,14147,Hierarchy.Power.ground,by decide,by decide⟩
def carrier : Rule := Rule.separate carrierF (by decide)
  ((GraphKit.Orders.dep_relation 1 0 0).trans (by decide))
def edge : Rule := Rule.separate edgeF (by decide) (GraphKit.Orders.dep_edge.trans (by decide))
def equality : Rule := Rule.separate (GraphKit.Table.testF atomic.equal) (by decide) (by decide +kernel)
def membership : Rule := Rule.separate (GraphKit.Table.testF atomic.member) (by decide) (by decide +kernel)

theorem opSmall (op : Basic) :
    depth (Q5Bounds.DoughertyJech.Embeddings.Relations.formula op) ≤ 1000 := by
  cases op <;> decide +kernel

def operation (op : Basic) : Rule :=
  Rule.separate (Q5Bounds.DoughertyJech.Embeddings.Relations.formula op) (by decide) (opSmall op)

end Paid

def rules : List Rule := [
  Paid.compare, Paid.power, Paid.carrier, Paid.edge, Paid.equality, Paid.membership,
  Paid.operation .bot, Paid.operation .imp, Paid.operation .eq, Paid.operation .mem,
  Paid.operation .all, Paid.operation .first, Paid.operation .lift, Paid.operation .const]

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
