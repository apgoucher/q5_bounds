import Q5Bounds.Q5.Lower.Frontend.ForcingHeadSitePack
import Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts

/-! # Supplying a site plan from the opened intermediate head -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private bearingSize from Q5Bounds.Q5.Lower.Frontend.CodePreparedForce

open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
open Pin (P Witnesses graphFields)
open Order.Compose (Ground)
variable {Ω Δ : List (HF.Formula 1)} {G s : HF.Formula 1}

abbrev atHead (s : HF.Formula 1) :=
  tr (⟨14,15,16⟩ : Site 19) 13 (fun _ => 17) s

theorem atHead_eq (s : HF.Formula 1) :
    rename shift (tr location 0 checkSlots s) = atHead s := by
  rw [tr,Line.Ground.renameTranslate]
  rfl

/-- Exactly the overhead for opening and discharging the graph and pin
fields is reserved from the local forcing budget. -/
theorem fromHead (sm : depth s ≤ 2^246)
    (body : Pf (expanded Ω) (atHead s) (floorHeight-630)) :
    Pf (localAt Ω R) (tr location 0 checkSlots s) floorHeight := by
  have a : depth (tr location 0 checkSlots s) ≤ 86 + 4 * depth s :=
    Line.Ground.depth_bound ..
  have b : price (tr location 0 checkSlots s) + 64 ≤ K := by
    unfold price K
    omega
  rw [← atHead_eq] at body
  exact pad (useFacts b body) (by decide)

def plan (stages : Prepared.Stages Δ G)
    (pick : Pf (Line.acceptable :: Ω) (chosen R) (2^253-2048))
    (sm : ∀ s ∈ Δ, depth s ≤ 2^246)
    (prove : ∀ s ∈ Δ, Pf (expanded Ω) (atHead s) (floorHeight-630)) :
    SitePlan Ω where
  Δ := Δ
  G := G
  R := R
  stages := stages
  small := small
  choose := pick
  depth := sm
  facts := fun s h => fromHead (sm s h) (prove s h)

/-- The setup theory already supplies equality, intersection and the
level induction used for the two pins. No second graph is opened. -/
def setupPlan {k d : Nat} {u : HF.Formula (9+k)} {g : Fin 19 → Fin (9+k)}
    {C S c : Fin (9+k)}
    (graph : closedAtInput Critical.graph ∈ Ω)
    (allocation : Pf (withGraph (setupTheory Ω)) (telescope 9 k u) d)
    (size : price (telescope 9 k u) + 64 ≤ K)
    (height : max d (P+926+k*48)+3 ≤ 2^253-2800)
    (slots : graphFields g = shiftSlots 9 k ∘ Fin.castSucc)
    (input : g 18 = shiftSlots 9 k 8)
    (build : Ground (Pin.scope (setupTheory Ω) u) →
      Pf (Pin.scope (setupTheory Ω) u) (rename (graphFields g) anchor) 0 →
      Witnesses (Pin.scope (setupTheory Ω) u) g C S c)
    (stages : Prepared.Stages Δ G)
    (sm : ∀ s ∈ Δ, depth s ≤ 2^246)
    (prove : ∀ s ∈ Δ, Pf (expanded (setupTheory Ω)) (atHead s) (floorHeight-630)) :
    SitePlan (setupTheory Ω) :=
  plan stages (choose (setupKept graph) (orderInputs Ω).equality (orderInputs Ω).meet
    (orderInputs Ω).levels allocation size height slots input build) sm prove

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
