import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexInside
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexOrder
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalBound
import Q5Bounds.Q5.Lower.Frontend.CodeComposeRankOrdLeft

/-! # Bound all stages of W by the chosen second rank

The three slots in the pure deduction are W, its enclosing section Y
and the rank of Y. The section proof and the rank equation are supplied
in this same context. Induction and extensionality are closed laws. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.Quot
open GraphKit (ambient)
open Source.Forcing.Realize.Critical
open RawUnion (Idx)
open Graph (up)
open SetArithmetic (two three)
open Stored (H D)
open Measure.Pinned (binary)
open Order.Compose (sub)
open Order.Compose
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
open private Stored.readAll Stored.readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.readMember from Q5Bounds.Q5.Lower.Frontend.ForcingGraphDown

private def positions : Fin 3 → Idx frame := three (arrive W) target lambda

private theorem cutInputs : Stored.S scope positions cutFrame (2^253+4650) := by
  have hw := (((((liveW.lift .raw).weaken Third.law).lift .raw).weaken (ranked (up L))).lift .raw
    |>.weaken (ranked (up Third.Y)))
  have hy := (((Third.live.lift .raw).weaken (ranked (up L))).lift .raw).weaken (ranked (up Third.Y))
  have ht := (readRank (P:=leftCtx) (up Third.Y)).1
  have live : ∀ i, H scope (positions i) (2^253+4650) :=
    Fin.cases (Stored.grow hw) (Fin.cases (Stored.grow hy)
      (Fin.cases (Stored.grow ht) fun i => i.elim0))
  have e := Stored.init eqLaws (d:=2^253+4650) (by decide) positions live
  refine ⟨live,?_⟩
  intro p hp
  rcases List.mem_append.mp hp with h|h
  · rw [Line.read_ambient]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · have i := belowImage
      rw [show two (nm (arrive W)) (nm target) = nm ∘ two (arrive W) target
          from (SetArithmetic.two_map ..).symm] at i
      rw [sub,Stored.readAll,Stored.readImp,Stored.readMember,Stored.readMember] at i ⊢
      exact Stored.grow i
    · rw [Rho.rank,binary,Local.ambientRename,SetArithmetic.two_map]
      exact Stored.grow (readRank (P:=leftCtx) (up Third.Y)).2
    · rw [Order.closed,Local.ambientRename,
        show (nm ∘ positions) ∘ (Fin.elim0 : Fin 0 → Fin 3) = Fin.elim0 from funext fun i => i.elim0]
      have i := Hierarchy.inductionGround (Rho.F 0) ((Rho.fSize _).trans (by decide))
      exact atRanks (i.enlarge (by decide) le_rfl)
    · rw [Order.closed,Local.ambientRename,
        show (nm ∘ positions) ∘ (Fin.elim0 : Fin 0 → Fin 3) = Fin.elim0 from funext fun i => i.elim0]
      exact Stored.grow (atRanks (Hierarchy.extensionality.enlarge (by decide) le_rfl))
  · exact e.facts _ h

theorem cutBound (a : Rho.FixedPoint) (b : Rho.Contained) :
    D scope (boundLaw (arrive W) lambda) ceiling := by
  have t := (cutOf a b).transport le_rfl cutInputs
  rw [Line.read_ambient,bound,Stored.readAll,Stored.readImp,Stored.readImp,
    Stored.readMember,Stored.readMember,GraphKit.Premise.atIndex,Local.ambientRename] at t
  exact Stored.grow t

theorem allStagesBelow : D scope (boundLaw (arrive W) lambda) ceiling :=
  cutBound Rho.fixedPoint Rho.contained

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
