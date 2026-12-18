import Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildWork
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagInterpret
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagRank
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveRecover

/-! # Using the same rank at all three internal verification stages

The bare region and the rank properties are bundled before the table
construction. The decoder of theory leaves and the root comparison see
the resulting *same* table history. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open Force
open GraphKit (depth)
open Prepared.Bearing
open Prepared.Tag (rankF rankDepth)
variable {Ω Λ : List (HF.Formula 1)} {Δ : List (HF.Formula 0)}

def decoderAt (Λ : List (HF.Formula 1)) := decoderExtras ++ (rankLaw rankF :: Λ)

/-- Closed auxiliary laws for the two forms of theory axiom can be
chosen independently of the formula whose truth is being tested. -/
theorem Work.atChosenRank (rank : atRank Ω rankF)
    (sz : ∀ u ∈ Λ, depth u ≤ 2^246)
    (sup : ∀ u ∈ Λ, Pf (Prepared.localAt (target (site Ω)) HeadSite.R)
      (tr Prepared.location 0 Prepared.checkSlots u) floorHeight)
    (paid : ∀ p ∈ Δ, closedAtInput p ∈ decoderAt Λ)
    (scheme : Prepared.Tag.SchemeRead rankF (adjoinF :: Δ))
    (run : Prepared.Comparison.Root.Read (decoderAt Λ) rankF) :
    Work Ω (rankLaw rankF :: Λ) rankF := by
  have inc : ∀ u ∈ Prepared.Parse.extras, u ∈ decoderAt Λ :=
    fun _ i => List.mem_append_left _ (.tail _ i)
  have sm := rankDepth.trans (show 1024 ≤ 2^245 by decide)
  have use : ∀ u ∈ adjoinF :: Δ, closedAtInput u ∈ decoderAt Λ := by
    intro u i
    rcases List.mem_cons.mp i with rfl | i
    · exact List.mem_append_left _ List.mem_cons_self
    exact paid _ i
  exact Work.fromRank sm rank sz sup
    (Prepared.Tag.theory inc use sm Prepared.Tag.atRank List.mem_cons_self scheme)
    (Prepared.Comparison.comparison inc sm (Prepared.Comparison.Root.toRead inc run))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
end
