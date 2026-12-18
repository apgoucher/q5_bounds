import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewAvail

/-! # Opening the two rank computations before introducing their witnesses -/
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

open private Stored.readAll Stored.readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.readMember Stored.readExists from Q5Bounds.Q5.Lower.Frontend.ForcingGraphDown
open Measure.Pinned (binary registered)
open SetArithmetic (rename)
open Force (Pf get)

open Source.Forcing.Realize (goodHead)
open GraphKit (depth_rename depth_and depth_ex)
open GraphKit.Orders (carrierF edgeF setF)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (level)
open ForcedFinish.Link.Accept.Natural (shift)
open Hierarchy.FirstHead (table)
open VonNeumannArithmetic (ex)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
namespace DC

open private DC.carryClosed from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexOrderOpen
open ForcedFinish.Link (quantified)
open private Stored.downNew from Q5Bounds.Q5.Lower.Frontend.ForcingGraphDown

private theorem rankAt {x : Idx (.raw :: env)} (live : H Third.scope x (ceiling-3)) :
    D Third.scope (existsRank x) ceiling := by
  let σ := fun _ : Fin 1 => x
  have h : Stored.S Third.scope σ [Order.closed 1 (Hierarchy.Compute.total .rank)] (ceiling-3) := by
    refine ⟨fun _ => live,?_⟩
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [Line.read_ambient,Order.closed,Local.ambientRename,
      show (nm ∘ σ) ∘ (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0 from funext fun i => i.elim0]
    exact Stored.grow (DC.carryClosed (DC.carryClosed (DC.carryClosed (DC.carryClosed
      (DC.carryClosed (Hierarchy.Compute.atSetup .rank))))))
  have u := (availableAt .rank).transport le_rfl h
  rw [Line.read_ambient,Hierarchy.rankSyntax,Stored.readExists,
    show nm ∘ Stored.downNew σ = two top (nm (up x)) from
      funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))] at u
  exact expose (priceValue .here (up x)) u

theorem existence : Existence :=
  ⟨rankAt (Stored.grow ((liveL.lift .raw).weaken Third.law)),rankAt (Stored.grow Third.live)⟩

end DC
end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
