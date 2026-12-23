import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedBuild
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedRemaining
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphBuild
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphAtomic
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFirst

/-! # A fixed trace, seed and restriction before both selections

Each extension receives the same graph, the image of ℓ, the seed
and its order isomorphism. In particular the test at the selected
measure can use the seed's original bound by the image of ℓ.
-/
set_option pp.maxSteps 1100
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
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

variable {S : Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr

open Measure.Seed.Support.Pick (assign)

theorem Trace.fromGraph (paid : ∀ q ∈ Image.filters, q ∈ ps)
    (edge : closedAtInput GraphTable.edge.rule.sentence ∈ Funded.inputs ps)
    (atoms : ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {W M L H t B k S},
      Head ps Γ α W M L H t B k → Collection.Domain Γ α W M L S → Atomic Γ α S)
    (remaining : Remaining ps) : Trace ps := by
  intro n₀ Γ₀ α₀ W₀ M₀ L₀ H₀ t₀ B₀ k₀ a₀ go
  refine pad (a₀.firstCheck (d:=320*T+2^240) ?_) (by decide)
  intro n Γ e₀ i₀ m₀ ck₀ sm₀
  let a := a₀.map i₀
  let α := e₀ ∘ α₀
  let W := e₀ W₀
  let M := e₀ M₀
  let L := e₀ L₀
  let H := e₀ H₀
  let t := e₀ ∘ t₀
  let B := e₀ B₀
  let k := e₀ k₀
  refine pad (Collection.withDomainCut (d:=320*T+2^230) a.origin a.un a.high ?_) (by decide)
  intro m Δ f i S dom
  have b := a.map i
  have A := atoms b dom
  refine pad (withGraph (d:=320*T+2^220) b dom A edge ?_) (by decide)
  intro r Θ g h J graph
  have ih := comp i h
  have dom' := dom.map h
  have A' := A.map h
  refine pad (Image.withSeed (d:=320*T+12010) paid (a.map ih) dom' A' graph ?_) (by decide)
  intro l Ξ u v y s j ny link wit
  have full := comp ih v
  have rows := graph.map v
  refine go (comp i₀ full) (u J) s j (pad rows.live (by decide)) (pad wit.seed (by decide))
    (pad wit.restriction (by decide)) ?_
  intro l' Ψ z e Z D frame
  let ρ := assign (z ∘ slots (u (g (f B))) (u (g (f k))) (u (g (f (t 0)))) (u J) s) Z D
  have ve := comp v e
  have c : TraceFrame ps Ψ (z ∘ u ∘ g ∘ f ∘ α) (z (u (g (f W)))) (z (u (g (f M))))
      (z (u (g (f L)))) (z (u (g (f H)))) (z ∘ u ∘ g ∘ f ∘ t)
      ρ (z j) (z (u (g S))) (z y) :=
    ⟨frame,dom'.map ve,⟨z (u (g (f m₀))),ck₀.map (comp full e),sm₀.map (comp full e)⟩,
      A'.map ve,rows.map e,carry e ny,carry e link,wit.map e⟩
  exact c.tests (remaining c)

theorem Trace.fromSigned (paid : ∀ q ∈ Image.filters, q ∈ ps)
    (edge : closedAtInput GraphTable.edge.rule.sentence ∈ Funded.inputs ps)
    (run : Collection.Cross.Run) (rooms : Collection.Cross.ReadyRooms (Funded.inputs ps))
    (payment : Collection.Payment (Funded.inputs ps)) (remaining : Remaining ps) :
    Trace ps := by
  refine Trace.fromGraph paid edge ?_ remaining
  intro n Γ α W M L H t B k S h dom
  exact atomic run rooms payment h.origin dom

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
