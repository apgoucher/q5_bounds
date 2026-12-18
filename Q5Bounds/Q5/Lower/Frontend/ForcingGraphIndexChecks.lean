import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexOrderOpen
import Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowInput

/-! # Check names for the chosen rank and its two forcing tables

The graph construction proving existence of a check name is uniform in
the object. Consequently the proof is retained through both rank choices
and through the two forcing table choices. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Uniform (inputScope)
open Graph (C up)
open GraphKit (ambient depth Clause levelFormula stageAbove boundedStage)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both)
open VonNeumannArithmetic (entry andF)
open Force (K)
open Stored (H D J imageOf six)
open GraphKit.Premise (aboveOmega)
open RawCollect (guardRank)
open Source.Forcing.Realize (dcStage)
variable {F : Ctx} {Γ : Assumptions F} {d h k n : Nat}
  {a c t : Idx F}

namespace Index
open GraphKit (rankFormula)
open SetArithmetic (two)
open private Stored.guardedForall from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
variable {G : Ctx} {x y u v e b : Idx F}

open private DC.carryClosed DC.recordFacts
  from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexOrderOpen
namespace DC
open Hierarchy.FirstHead (checks locate bad)
open Hierarchy.FirstHead.CheckLow.Build (readChecks atSetup allChecks)
open GraphKit.Orders (carrierF edgeF)

/-- Both actual tables and the chosen first rank have live guards long
before the full rank budget is needed. -/
theorem liveAtTables : ∀ i, D tables (guard (positioned i)) 24 := by
  have q := DC.recordFacts (Γ:=scope) (x:=kappa) smallR
  have p := DC.recordFacts (Γ:=firstTable) (x:=up kappa) smallC
  have e : H tables (up .here) 10 := (q.1.lift .raw).weaken _
  have t : H scope kappa 12 :=
    (((readRank (P:=Third.scope) (up L)).1).lift .raw).weaken (ranked (up Third.Y))
  have k : H tables (up (up kappa)) 16 :=
    ((((t.lift .raw).weaken (recordAt edgeF kappa)).lift .raw).weaken _)
  exact Fin.cases (Stored.grow p.1) (Fin.cases (Stored.grow e)
    (Fin.cases (Stored.grow k) fun i => i.elim0))

theorem check : D tables (ambient checks positioned) ceiling := by
  have i : D tables (ambient allChecks Fin.elim0) (2^253+9964) :=
    DC.carryClosed (DC.carryClosed (atRanks Hierarchy.FirstHead.CheckLow.Build.atSetup))
  exact Stored.grow (readChecks liveAtTables i)

theorem challenges
    (locateFailure : D tables (ambient locate positioned) ceiling)
    (noContainer : D tables (ambient ((bad 2).imp .bot) positioned) ceiling) :
    Challenges := ⟨check,locateFailure,noContainer⟩

end DC
end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
