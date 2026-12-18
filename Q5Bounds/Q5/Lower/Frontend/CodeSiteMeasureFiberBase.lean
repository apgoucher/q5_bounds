import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureNormal

/-! # The separation predicate for a fiber of a graph

Select x from a using the graph g and index i as the two parameters.
-/
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.Fiber
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)

def test : HF.Formula 5 := entry 1 0 2

theorem small : depth test ≤ 210 := by decide +kernel

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.Fiber
