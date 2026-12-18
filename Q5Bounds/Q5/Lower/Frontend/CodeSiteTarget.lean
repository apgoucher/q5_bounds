import Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildSupply
import Q5Bounds.Q5.Lower.Frontend.CodeSiteSeedImage
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseFour
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapTests
import Q5Bounds.Q5.Lower.Frontend.CodeSiteParse
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphAssemble

/-! # A single forcing context for the parser, graph and decoder

Adjoin the eligibility separation and graph to the input theory before
registering the filters. The condition proof and every local decoder
law then refer to the same prepared site. Additional decoder hypotheses
may be installed together, without rebuilding the arithmetic parser. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction CodeInduction.ForcedFinish
open Force Decide
open GraphKit (depth)
open Prepared.Bearing Prepared.Bearing.HeadSite Source.Forcing.Realize
open Row.Rejection (registrations smallRegistrations)
open Symmetry.Image (selected graphRules)
variable {Ω : List (HF.Formula 1)}

def endowed (Ω : List (HF.Formula 1)) :=
  closedAtInput Five.domainLaw :: closedAtInput Critical.graph :: Ω

theorem endowedBackground (h : Background Ω) (s : GraphCollect.Assemble.Levels) : Background (endowed Ω) :=
  Five.domainBackground (GraphCollect.addGraph h (GraphCollect.Assemble.ofInputs s GraphCollect.Assemble.registeredAll))

abbrev site (Ω : List (HF.Formula 1)) := seedSelected [] (endowed Ω)

theorem retained {p : HF.Formula 1} (i : p ∈ endowed Ω) : p ∈ site Ω :=
  List.mem_append_right _ (List.mem_append_right _
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ i)))))))

theorem fixedFacts :
    ∀ u ∈ decoderExtras, Pf (Prepared.localAt (target (site Ω)) HeadSite.R)
      (tr Prepared.location 0 Prepared.checkSlots u) floorHeight := by
  apply decoderFacts (seedOrders [] (endowed Ω)) _ _ HeadSite.small
  · exact Mono.Extra.contains registrations _ _
      (List.mem_append_right _ List.mem_cons_self)
  · exact List.mem_append_right _ (List.mem_append_right _
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))

def laws (Λ : List (HF.Formula 1)) :=
  DecoderLookup.inputs ++ Mono.inputs ++ (decoderExtras ++ Λ)

structure Work (Ω Λ : List (HF.Formula 1)) (G : HF.Formula 1) : Prop where
  small : depth G ≤ 2^245
  sizes : ∀ u ∈ Λ, depth u ≤ 2^246
  supply : ∀ u ∈ Λ, Pf (Prepared.localAt (target (site Ω)) HeadSite.R)
    (tr Prepared.location 0 Prepared.checkSlots u) floorHeight
  build : Children.D (Prepared.numbers (laws Λ)) (Prepared.telescope 4 3 (Prepared.tables G))
    Prepared.stageCost
  tag : Children.D (Prepared.history (laws Λ) G)
    (SetArithmetic.rename (SetArithmetic.two 0 1) Line.theoryF) Prepared.stageCost
  comparison : Children.D (Prepared.response :: Prepared.history (laws Λ) G)
    Prepared.positive Prepared.stageCost

theorem assemble {Λ : List (HF.Formula 1)} {G : HF.Formula 1}
    (body : Work Ω Λ G)
    (pins : Pf (Five.context (target (site Ω))) (Prepared.telescope 19 2 Five.Four)
      (2^253-3307)) : Nonempty (Plan (site Ω)) := by
  refine ⟨⟨decoderExtras ++ Λ,G,HeadSite.R,⟨body.small,Prepared.Parse.derive ?_,
    body.build,body.tag,body.comparison⟩,HeadSite.small,?_,?_,?_⟩⟩
  · exact fun _ h => List.mem_append_left _ (.tail _ h)
  · exact Five.chooseWithFour (Ω:=endowed Ω) (retained List.mem_cons_self)
      (retained (.tail _ List.mem_cons_self)) pins le_rfl
  · intro u hu
    exact (List.mem_append.mp hu).elim (decoderExtrasSmall u) (body.sizes u)
  · intro u hu
    exact (List.mem_append.mp hu).elim (fixedFacts u) (body.supply u)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
end
