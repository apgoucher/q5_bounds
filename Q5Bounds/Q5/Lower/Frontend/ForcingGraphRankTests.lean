import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapTests
import Q5Bounds.Q5.Lower.Frontend.CodeLocalLevel

/-! # Registering the graphs of rank, level and singleton
These are three independent instances of the same pair of tests.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit
open SetArithmetic (rename)
open Force (K Pf get pad)
open Prepared (telescope telescopeDepth shiftSlots openBlock closeBlock)

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing Source.Forcing.Realize
open Stored (D)

open Critical.Local

structure AvailableFunction (P : HF.Formula 2) : Prop where
  move : D opened (atGraph .here (Clause.move P).law) (2^253+100)
  pull : D opened (atGraph .here (Clause.reflect P).law) 50600

theorem registerFunction {P : HF.Formula 2} (sz : depth P ≤ 574)
    (take : ∀ t ∈ functionTests P, t ∈ standard Critical.requests) :
    AvailableFunction P :=
  ⟨moveAt P (by decide) (sz.trans (by decide)) (take _ (.tail _ List.mem_cons_self)),
    reflectVia sz (take _ List.mem_cons_self)⟩

theorem ranksRegistered : AvailableFunction rankFormula :=
  registerFunction (by decide +kernel) (fun _ i => inRank i)

theorem levelsRegistered : AvailableFunction levelFormula :=
  registerFunction (by decide +kernel) (fun _ i =>
    inHierarchy (List.mem_append_left _ (List.mem_append_right _ i)))

theorem singletonRegistered : AvailableFunction singleFormula :=
  registerFunction (by decide +kernel) (fun _ i => inHierarchy (List.mem_append_right _ i))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble
end
