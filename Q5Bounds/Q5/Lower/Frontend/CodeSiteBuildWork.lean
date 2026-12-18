import Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildHead
import Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildRegion

/-! # The lookup plan using one chosen rank
The parser and the rank share the decoder inputs. Additional facts
for theory tags and numerical comparison can be appended in Λ.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open Force
open GraphKit (depth)
open Prepared.Bearing
variable {G : HF.Formula 1} {Ω Λ : List (HF.Formula 1)}

theorem tableStage (sm : depth G ≤ 2^245)
    (h : rankLaw G ∈ Λ) :
    Children.D (Prepared.numbers (laws Λ)) (Prepared.telescope 4 3 (Prepared.tables G))
      Prepared.stageCost :=
  Prepared.Construct.ofBare (Λ:=decoderExtras ++ Λ)
    (fun _ i => List.mem_append_left _ i) sm (List.mem_append_right _ h)

theorem Work.fromRank (sm : depth G ≤ 2^245) (rank : atRank Ω G)
    (sz : ∀ u ∈ Λ, depth u ≤ 2^246)
    (sup : ∀ u ∈ Λ, Pf (Prepared.localAt (target (site Ω)) HeadSite.R)
      (tr Prepared.location 0 Prepared.checkSlots u) floorHeight)
    (tag : Children.D (Prepared.history (laws (rankLaw G :: Λ)) G)
      (SetArithmetic.rename (SetArithmetic.two 0 1) Line.theoryF) Prepared.stageCost)
    (comparison : Children.D (Prepared.response :: Prepared.history (laws (rankLaw G :: Λ)) G)
      Prepared.positive Prepared.stageCost) :
    Work Ω (rankLaw G :: Λ) G := by
  refine ⟨sm,?_,?_,tableStage sm List.mem_cons_self,tag,comparison⟩
  · intro p i
    rcases List.mem_cons.mp i with rfl | i
    · exact rankLawSize sm
    exact sz _ i
  · intro p i
    rcases List.mem_cons.mp i with rfl | i
    · exact rankAtSite sm rank
    exact sup _ i

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
end
