import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryCombine
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixArea
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMarkName
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecisionRun
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortKeys

/-! # All ground instances used for short-history decisions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction
open CodeInduction.Quot
open SetArithmetic (three)
open GraphKit (depth depth_rename)
open GraphKit.Premise (atIndex)
open Force (Site Pf K pad comp carry carryValid checkAt edge)
open GroundRules (Ready Rule)
open Source.Forcing.Realize.Critical
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
open DC.First (tr)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Φ : List (HF.Formula 7)}
  {w : Site n} {q η t B Y X F S σ p : Fin n}

open Search.Reflection.Operation.Forward.Joint.Lookup.Listing

def generalRules : List Rule :=
  lowRule :: Power.Recode.Common.MixedHistory.Projected.allFees

def fullRules : List Rule :=
  Readback.test.rule :: (generalRules ++ decisionRules)

theorem fullLength : fullRules.length ≤ 2^229 := by decide +kernel

theorem splitFees (paid : Ready Γ fullRules) :
    Ready Γ [Readback.test.rule] ∧ Ready Γ generalRules ∧ Ready Γ decisionRules := by
  refine ⟨?_,paid.restrict (fun _ i => .tail _ (List.mem_append_left _ i)),
    paid.restrict (fun _ i => .tail _ (List.mem_append_right _ i))⟩
  intro z hz
  obtain rfl := List.mem_singleton.mp hz
  exact paid _ (.head _)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
