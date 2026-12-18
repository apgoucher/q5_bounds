import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportOpen
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupportConclude

/-! # The support test in a trace frame -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
namespace SupportedIndex

theorem required {ps : List (HF.Formula 5)} (paid : test ∈ ps) (run : Collection.Cross.Run)
    (rooms : Collection.Cross.ReadyRooms (Funded.inputs ps))
    (payment : Collection.Payment (Funded.inputs ps)) :
    Required ps (Measure.Seed.Support.test 1 3 4 5 6) :=
  fromProof conclude paid ⟨run,rooms,payment⟩

end SupportedIndex
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
