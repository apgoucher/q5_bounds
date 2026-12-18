import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionTablesScope
import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionFormula

/-! # Moving the denial and the limit-stage assertion in the same graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing.Realize.Critical
open CodeInduction.Quot
open CodeInduction
open GraphKit
open GraphKit.Premise (atIndex)
open Measure.Pinned (registered)
open Force (Pf K pad)
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
open private activate from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexClosedInput
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n : Nat} {Γ : List (HF.Formula n)} {E W R L Y κ l : Fin n}

def laws (E : Fin n) : List (HF.Formula n) :=
  [registered E (.move rejection), registered E (.move Orders.limitStage)]

private theorem stageSize : depth Orders.limitStage ≤ 580 := by decide +kernel

theorem lawsPaid : Shared (laws 0) := by
  refine ⟨liveSeven,?_⟩
  intro p hp
  rw [Line.read_ambient]
  simp only [laws,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · rw [registered,Local.ambientRename]
    exact Stored.grow (activate (moveAtSix rejection (by decide) rejectionSize
      (inForcing (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  · rw [registered,Local.ambientRename]
    exact Stored.grow (activate (moveAt Orders.limitStage (by decide) stageSize
      (inLift (.head _))))

private theorem costOf {k} (P : HF.Formula k) (arity : k ≤ 6) (sz : depth P ≤ 580) :
    price (registered E (.move P)) ≤ K := by
  apply capGap
  rw [registered,depth_rename]
  apply (Clause.depth_law _).trans
  simp only [Clause.complexity,Clause.arity]
  omega

theorem lawsCost (p : HF.Formula 7) (hp : p ∈ laws 0) : price p ≤ K := by
  rcases List.mem_cons.mp hp with rfl|hp
  · exact costOf _ (by decide) rejectionSize
  obtain rfl := List.mem_singleton.mp hp
  exact costOf _ (by decide) stageSize

theorem limits (c : Initial.Context Γ E W R L Y κ l)
    (o : Pf Γ (atIndex Orders.both κ) (2^241))
    (law : Pf Γ (registered E (.move Orders.limitStage)) 0) :
    Pf Γ (atIndex Orders.limitStage κ) (2^242) ∧
    Pf Γ (atIndex Orders.limitStage l) (2^242) := by
  have h : depth Orders.both ≤ 1000 := by decide +kernel
  rw [atIndex,Orders.both,Line.rename_and] at o
  have low : Pf Γ (atIndex Orders.limitStage κ) (2^241+24) :=
    o.right (capGap (by rw [←Line.rename_and,depth_rename]; exact h))
  have high := applyOne (stageSize.trans (by decide)) law c.ranks.1 low
  exact ⟨pad low (by decide), pad high (by decide)⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
