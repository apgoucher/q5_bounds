import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapInput
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapPack

/-! # Supplying the measured graph sequent in a raw proof
All 16 inputs refer to the same six slots, with E in slot 0.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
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
  {E W R κ l L : Idx F}
open private Stored.guardedForall Stored.readAll Stored.fresh Stored.readImp
  from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction

open Measure.Pinned (registered binary image)
open private Stored.readMember Stored.readExists Stored.downNew
  from Q5Bounds.Q5.Lower.Frontend.ForcingGraphDown
open private liftGap from Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapTests

def entries : List (HF.Formula 6) :=
  [total 0 2, covered 0 2, bound 1 4, entry 0 1 2,
    GraphKit.Premise.atIndex GraphKit.Premise.downward 0,
    registered 0 (.move dcStage), registered 0 (.move (boundedStage dcStage)),
    registered 0 (.reflect (stageAbove dcStage)), registered 0 (.move (.mem 0 1 : HF.Formula 2)),
    .mem 3 1, .mem 4 2, VonNeumannArithmetic.twoStep 0 3 4, GraphKit.Premise.atIndex dcStage 3,
    binary levelFormula 5 3, fixedOn 0 5, GraphKit.Premise.atIndex aboveOmega 3]

private theorem readTotal (σ : Fin 6 → Idx F) :
    ambient (total 0 2) (nm ∘ σ) = totalLaw (σ 0) (σ 2) := by
  rw [total,Measure.Pinned.image,Stored.readAll,Stored.readImp,Stored.readMember,Stored.readExists,Stored.readEntry]
  rfl

private theorem readCovered (σ : Fin 6 → Idx F) :
    ambient (covered 0 2) (nm ∘ σ) = coveredLaw (σ 0) (σ 2) := by
  rw [covered,Measure.Pinned.image,Stored.readAll,Stored.readImp,Stored.readMember,Stored.readExists,Stored.readEntry]
  rfl

private theorem readBound (σ : Fin 6 → Idx F) :
    ambient (bound 1 4) (nm ∘ σ) = boundLaw (σ 1) (σ 4) := by
  rw [bound,Stored.readAll,Stored.readImp,Stored.readImp,Stored.readMember,Stored.readMember,
    GraphKit.Premise.atIndex,Local.ambientRename]
  rfl

private theorem readFixed (σ : Fin 6 → Idx F) :
    ambient (fixedOn 0 5) (nm ∘ σ) = fixedLaw (σ 0) (σ 5) := by
  rw [fixedOn,Stored.readAll,Stored.readImp,Stored.readMember,Stored.readEntry]
  rfl

private theorem readLevel (σ : Fin 6 → Idx F) :
    ambient (binary levelFormula 5 3) (nm ∘ σ) = levelLaw (σ 5) (σ 3) := by
  rw [binary,Local.ambientRename,SetArithmetic.two_map]
  rfl

theorem Input.supply (a : Input Γ E W R κ l L d) (g : Laws Γ E d) :
    Supply Γ (nm ∘ six E W R κ l L) entries K d := by
  refine ⟨a.live,?_⟩
  intro p hp
  rw [Line.read_ambient]
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [readTotal]; exact a.domain
  · rw [readCovered]; exact a.inside
  · rw [readBound]; exact a.cut
  · rw [Stored.readEntry]; exact a.left
  · rw [GraphKit.Premise.atIndex,Local.ambientRename]; exact g.lower
  · rw [registered,Local.ambientRename]; exact g.send
  · rw [registered,Local.ambientRename]; exact g.pass
  · rw [registered,Local.ambientRename]; exact g.reflect
  · rw [registered,Local.ambientRename]; exact g.relate
  · exact a.start
  · exact a.old
  · rw [Stored.readStep]; exact a.sendK
  · rw [GraphKit.Premise.atIndex,Local.ambientRename]; exact a.stageK
  · rw [readLevel]; exact a.levelK
  · rw [readFixed]; exact a.fixed
  · rw [GraphKit.Premise.atIndex,Local.ambientRename]; exact a.large

theorem Laws.initial : Laws opened .here (2^253+100) := by
  have p := stageTight
  have h : depth (stageAbove dcStage) ≤ 574 := by
    simp only [stageAbove,GraphKit.depth_and,depth,GraphKit.depth_rename]
    omega
  exact ⟨Stored.quotientDownward.enlarge le_rfl (by decide),stageMovement,boundedMovement,
    (reflectVia h (liftGap (List.mem_append_left _ (.tail _ List.mem_cons_self)))).enlarge
      le_rfl (by decide),memberMovement⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
