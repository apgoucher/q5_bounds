import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueFunded
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSliceBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFiberBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericFinish

/-! # One list of separation formulas for the comparison and the measure

Use the same two image predicates, the three Boolean and cone filters,
the normality fiber and the bounded intersection in both listings. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0
open GraphKit (depth)

def filters : List (HF.Formula 5) :=
  Image.filters ++ (Fiber.test :: SupportedIndex.test :: Slices.filters)

theorem filtersSmall : ∀ q ∈ filters, depth q ≤ 210 := by
  intro q h
  rcases List.mem_append.mp h with h | h
  · exact Image.small q h
  rcases List.mem_cons.mp h with rfl | h
  · exact Fiber.small
  rcases List.mem_cons.mp h with rfl | h
  · exact SupportedIndex.small
  exact Slices.small q h

def profile := Funded.comparison filters

theorem filterPaid {q} (h : q ∈ filters) : q ∈ profile :=
  List.mem_append_right _ (.tail _ (.tail _ h))

theorem imagesPaid : ∀ q ∈ Image.filters, q ∈ profile :=
  fun _ h => filterPaid (List.mem_append_left _ h)

theorem fiberPaid : Fiber.test ∈ profile :=
  filterPaid (List.mem_append_right _ List.mem_cons_self)

theorem supportPaid : SupportedIndex.test ∈ profile :=
  filterPaid (List.mem_append_right _ (.tail _ List.mem_cons_self))

theorem slicesPaid : ∀ q ∈ Slices.filters, q ∈ profile :=
  fun _ h => filterPaid (List.mem_append_right _ (.tail _ (.tail _ h)))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
