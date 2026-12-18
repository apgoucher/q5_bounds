import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexIdentify
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewLow
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexTrans

/-! # The fixed section at the first critical rank -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open Stored (D)
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow

theorem firstLevelFunded : D scope (levelLaw (arrive L) kappa) (2^253+2^242) :=
  firstLevelOf firstTrans levelUniqueLow singleUniqueLow

theorem firstLevel : LevelAt := Stored.grow firstLevelFunded

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
