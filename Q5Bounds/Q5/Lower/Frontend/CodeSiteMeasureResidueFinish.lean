import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueRepresentative
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionTransfer
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedTrace
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMovesAssemble
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegionFinish

/-! # Seed tests in the chosen frame

Both dense image arguments use the same action on the same graph.
Every remaining proof receives the frame with its actual two selections,
ordinal checks, graph, restriction and seed. A single signed computation
also supplies the cardinal test for the smaller ordinal.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T get pad comp carry checkAt named tr Bundle)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {B W M L H k z J s j : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt

open Superhuge (subset both)
open Two (domain orderType)
open Force (edge carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt active carryEq carryActive)
open Collection.Cross (Run ReadyRooms Boxes Up Down)
variable {x y p q S u : Fin n}

attribute [local irreducible] memAt eqAt

def Required (ps : List (HF.Formula 5)) (P : HF.Formula 7) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {W M L H t ρ j S u},
    TraceFrame ps Γ α W M L H t ρ j S u →
    Pf Γ (tr (targetSite α) (α 13) ρ P) (320*T+11840)

structure Outstanding (ps : List (HF.Formula 5)) : Prop where
  fiber : Required ps (Measure.Seed.fiber 4 5 6 2)
  support : Required ps (Measure.Seed.Support.test 1 3 4 5 6)
  card : Required ps (Superhuge.uncountableCardinal 2)
  down : Required ps (Measure.down 0)
  first : Required ps (Measure.first 1 2)
  next : Required ps (Measure.next 1 2)
  slice : ∀ z, Required ps (Measure.Seed.slice z 4 5 6 2)

theorem Outstanding.bundle (a : Outstanding ps) (c : TraceFrame ps Γ α W M L H t ρ j S u) :
    Bundle Γ (targetSite α) (α 13) ρ other (320*T+11840) := by
  refine ⟨fun P h => ?_⟩
  simp only [other,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a.fiber c
  · exact a.support c
  · exact a.card c
  · exact a.down c
  · exact a.first c
  · exact a.next c
  · exact a.slice .meet c
  · exact a.slice .complement c
  · exact a.slice .cone c

theorem Outstanding.remaining (a : Outstanding ps) (tools : Transport ps) : Remaining ps := by
  intro n Γ α W M L H t ρ j S u c
  exact ⟨c.denseImages tools,c.denseRegression tools.run tools.rooms tools.paid,a.bundle c⟩

open Collection.Cross (WithScope runOfPoints graphAction graphBijection)
open Measure.Pinned.Signed.Calc (PointTransfer)

theorem Transport.ofPoints (run : PointTransfer) (scope : WithScope (Funded.inputs ps))
    (paid : Collection.Payment (Funded.inputs ps)) (order : OrderUp) : Transport ps :=
  ⟨runOfPoints run,WithScope.rooms scope paid,paid,WithScope.boxes scope,order⟩

theorem Outstanding.afterPowers (a : Outstanding ps)
    (filters : ∀ q ∈ Image.filters, q ∈ ps)
    (edge : closedAtInput GraphTable.edge.rule.sentence ∈ Funded.inputs ps)
    (run : PointTransfer) (scope : WithScope (Funded.inputs ps))
    (paid : Collection.Payment (Funded.inputs ps)) (order : OrderUp) : AfterPowers ps := by
  have tools := Transport.ofPoints run scope paid order
  have trace : Trace ps := Trace.fromSigned filters edge tools.run tools.rooms tools.paid (a.remaining tools)
  intro n Γ α e
  exact Trace.afterPowers trace (Moves.ofAction (graphAction run paid scope)
    (graphBijection run paid scope)) e

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
