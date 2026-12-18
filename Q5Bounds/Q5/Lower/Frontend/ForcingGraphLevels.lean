import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapDomain
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapNames

/-! # From the critical segment to every graph premise -/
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

open private graphLive from Q5Bounds.Q5.Lower.Frontend.ForcingGraphMoveLaw

private theorem regionLive : H opened (up .here) 100 := by
  have a : Deduction Local.GraphDomain.scope Local.GraphDomain.packet 0 0 := .hyp .here
  have b : H Local.GraphDomain.scope .here 10 :=
    a.right.left.enlarge (of_decide_eq_true rfl) (by decide)
  exact ((b.lift .raw).weaken _).enlarge le_rfl (by decide)

theorem Prior.initial : Prior opened .here (up .here) (2^253+100) :=
  ⟨graphLive.enlarge le_rfl (by decide),regionLive.enlarge le_rfl (by decide),
    Stored.domainAll.enlarge le_rfl (by decide),Stored.domainOnly.enlarge le_rfl (by decide),
    Laws.initial⟩

abbrev Segment := D opened (fourNames .here (up .here)) (2^253+2^252)

theorem ofSegment (s : Segment) : Levels :=
  (Prior.initial.useNames s).enlarge le_rfl (by decide)

theorem conclude (s : Segment) : Local.GraphDomain.remaining :=
  finish (ofSegment s) registeredAll

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
