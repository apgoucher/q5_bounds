import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeed
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedCuts
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedOrder
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedTotal

/-! # The seed image of the checked ordinal

Allocate the image of the checked ordinal before opening either of
the two filters. All later tests keep that image and the two witnesses.
-/
set_option pp.maxSteps 1100
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Superhuge (bijective subset both)
open GraphKit (depth depth_and depth_ex depth_rename)
open Measure.Pinned (targetSite validAt)
open Force (Pf T Site tr named carry pad comp Bundle)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {α : Fin 19 → Fin n} {f : Fin n → Fin m} {w : Site n}
  {p J j l u s x y i z W M L H B k : Fin n}
  {ps : List (HF.Formula 5)} {t : Fin 6 → Fin n}

attribute [local irreducible] Force.tr

theorem withSeed {S : Fin n} (paid : ∀ q ∈ filters, q ∈ ps)
    (a : Head ps Γ α W M L H t B k) (dom : Collection.Domain Γ α W M L S)
    (atom : Atomic Γ α S) (graph : GraphOn Γ α S (t 5) J)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ u s j, Pf Δ (named (targetSite (f ∘ α)) u) 0 →
      Pf Δ (entry (f (α 5)) (f (t 0)) u) 0 →
      Witness Δ (f ∘ α) (f J) (f (t 0)) u s j → Pf Δ .bot d) :
    Pf Γ .bot (max d (56*T)+300) := by
  refine pad (dom.withImageCut (d:=max (55*T+10) d + 96) (R:=t 0) a.origin
    ⟨pad a.right.low (by decide),pad a.right.live (by decide)⟩ ?_) (by unfold T; omega)
  intro m Δ f i u _ link live
  have head := a.map i
  have rows := graph.map i
  have transfer := atom.map i
  have src := forcedTotal head (dom.map i) transfer rows (pad link (by decide))
    (pad live (by decide))
  refine withWitness (d:=d) paid head (f J) u rows.live (pad live (by decide))
    (pad rows.fn (by decide)) (Resolve.injectiveAt rows.resolve head.origin transfer)
    (Resolve.preservesAt rows.resolve head.origin transfer) src ?_
  intro m' Θ g h s j w
  exact go (comp i h) (g u) s j (carry h live) (carry h link) w

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.Image
end
