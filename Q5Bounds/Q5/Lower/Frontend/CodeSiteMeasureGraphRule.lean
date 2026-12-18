import Q5Bounds.Q5.Lower.Frontend.CodeSiteBoundedNameUse
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasurePairBase

/-! Register the ground trace test before choosing its funding or its witnesses. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
variable {n m : Nat}

def Child (U x : Fin n) : HF.Formula n :=
  ex (andF (.mem 0 U.succ) (Decide.Graph.tag x.succ 0))

theorem renChild (f : Fin n → Fin m) (U x : Fin n) :
    rename f (Child U x) = Child (f U) (f x) := rfl

/-- A trace row pairs a literal child of U with its image under the graph e.
    The pair name must already be live, and the row has an empty tag. -/
def edgeRow (U e N r : Fin n) :=
  ex (ex (ex (andF (Child U.succ.succ.succ 2)
    (andF (entry e.succ.succ.succ 2 1) (andF (PairName.pair 2 1 0)
      (andF (.mem 0 N.succ.succ.succ) (Decide.Graph.tag 0 r.succ.succ.succ)))))))

namespace GraphTable

def edge : BoundedName.Test 3 := ⟨edgeRow 1 2 3 0,by decide,by decide +kernel⟩

theorem edgeAt (σ : Fin 3 → Fin n) (r : Fin n) :
    edge.atRow σ r = edgeRow (σ 0) (σ 1) (σ 2) r := rfl

end GraphTable
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
