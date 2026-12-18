import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSlice

/-! # Selection predicates for binary intersections, relative complements and cones -/
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.Slices
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open Measure.Seed

def test (z : Slice) : HF.Formula 5 := literal z 0 1

def filters : List (HF.Formula 5) := [test .meet, test .complement, test .cone]

theorem small : ∀ q ∈ filters, depth q ≤ 210 := by
  simp only [filters,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

theorem funded (z : Slice) : test z ∈ filters := by
  cases z <;> simp [filters]

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.Slices
