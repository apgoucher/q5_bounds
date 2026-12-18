import Q5Bounds.Q5.Lower.Frontend.ForcingGraphReflect
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphAllMoves
import Q5Bounds.Q5.Lower.Frontend.GenericZFDCDepth

/-! # Three stage movement tests and the order relation on the same graph -/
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

/-- All four reflection laws and all eleven movement laws hold for one graph. -/
theorem registeredAll : Registered := registerOfReflection (fun hc => reflectLaw hc)

theorem moveAtSix {n : Nat} (P : HF.Formula n) (arity : n ≤ 6) (small : depth P ≤ 580)
    (ht : ambientTest P ∈ standard Critical.requests) :
    D opened (atGraph .here (Clause.move P).law) (2^253+100) :=
  moveLaw P arity small (Stored.movement P arity small ht)

theorem moveAt {n : Nat} (P : HF.Formula n) (arity : n ≤ 4) (small : depth P ≤ 580)
    (ht : ambientTest P ∈ standard Critical.requests) :
    D opened (atGraph .here (Clause.move P).law) (2^253+100) :=
  moveAtSix P (arity.trans (by decide)) small ht

private theorem liftGap {t : Test} (h : t ∈ dcGapTests) :
    t ∈ standard Critical.requests :=
  Critical.inLift (.tail _ (List.mem_append_right _ h))

theorem boundedDepth (P : HF.Formula 1) (s : depth P ≤ 571) :
    depth (boundedStage P) ≤ 580 := by
  simp only [boundedStage,stageAbove,depth_ex,depth_and,depth_rename,depth]
  omega

theorem stageMovement :
    D opened (atGraph .here (Clause.move dcStage).law) (2^253+100) :=
  moveAt dcStage (by decide) Critical.stageDepth
    (liftGap (List.mem_append_left _ List.mem_cons_self))

theorem boundedMovement :
    D opened (atGraph .here (Clause.move (boundedStage dcStage)).law) (2^253+100) :=
  moveAt _ (by decide) (boundedDepth _ Critical.stageTight)
    (liftGap (List.mem_append_left _ (.tail _ (.tail _ List.mem_cons_self))))

theorem headMovement :
    D opened (atGraph .here (Clause.move (boundedStage goodHead)).law) (2^253+100) :=
  moveAt _ (by decide) (boundedDepth _ (Critical.goodHeadDepth.trans (by decide)))
    (liftGap (List.mem_append_right _ List.mem_cons_self))

theorem memberMovement :
    D opened (atGraph .here (Clause.move (.mem 0 1 : HF.Formula 2)).law) (2^253+100) := by
  have test : Clause.move (.mem 0 1 : HF.Formula 2) ∈ tests.clauses :=
    List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  exact moveAt _ (by decide) (by decide) (Critical.inNames test)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble
end
