import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraph
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegionTrace

/-! # The allocated trace and seed at the two selected sets

Keep the precise names chosen before the domain and the measure.
In the selected slots, ℓ is ρ 2, the trace is ρ 5, and the seed is ρ 6.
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

structure TraceFrame (ps : List (HF.Formula 5)) (Γ : List (HF.Formula n))
    (α : Fin 19 → Fin n) (W M L H : Fin n) (t : Fin 6 → Fin n)
    (ρ : Fin 7 → Fin n) (j S u : Fin n) : Prop where
  frame : Frame ps Γ α W M L H t ρ j
  dom : Collection.Domain Γ α W M L S
  middle : ∃ m, Checked.Card.FirstCheck Γ α m ∧ Inside Γ (targetSite α) L m 0
  atom : Atomic Γ α S
  graph : GraphOn Γ α S (t 5) (ρ 5)
  live : Pf Γ (named (targetSite α) u) 0
  link : Pf Γ (entry (α 5) (ρ 2) u) 0
  witness : Image.Witness Γ α (ρ 5) (ρ 2) u (ρ 6) j

theorem TraceFrame.map (a : TraceFrame ps Γ α W M L H t ρ j S u)
    (i : Force.extend f Γ Δ) :
    TraceFrame ps Δ (f ∘ α) (f W) (f M) (f L) (f H) (f ∘ t) (f ∘ ρ) (f j) (f S) (f u) :=
  ⟨a.frame.map i,a.dom.map i,by
      obtain ⟨m,j,t⟩ := a.middle
      exact ⟨f m,j.map i,t.map i⟩,a.atom.map i,a.graph.map i,carry i a.live,
    carry i a.link,a.witness.map i⟩

theorem TraceFrame.function (a : TraceFrame ps Γ α W M L H t ρ j S u) :
    Pf Γ (tr (targetSite α) (α 13) (fun _ => ρ 5) (functional (0 : Fin 1))) (320*T) :=
  pad a.graph.fn (by decide)

theorem TraceFrame.zero (a : TraceFrame ps Γ α W M L H t ρ j S u) :
    ZeroRows Γ α (ρ 5) :=
  ZeroRows.ofFifth a.frame.head a.dom a.graph.row

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
