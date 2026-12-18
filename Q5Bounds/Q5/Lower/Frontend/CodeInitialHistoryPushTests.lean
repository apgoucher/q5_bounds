import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryReply
import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionFixed

/-! # The five tests for moving a partial history

Register the two binary atomic tests, the negative equality test used
for reflection, and both ternary tests. The sixth test, denial of a
solution, was already paid for by the outer exclusion argument. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename)
open Force (Site Pf K get pad comp carry checkAt edge)
open HeadForcing.Dependent (History Link)
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice (seqFormula)
open Measure.Pinned (registered)
open Source.Forcing.Realize.Critical
variable {n m k d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w v : Site n} {α : Fin 7 → Fin n}
    {E κ p t η r x C B T C' B' r' x' q y y' a i : Fin n}

open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction.Quot
open GraphKit
open Hierarchy.FirstHead
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
open private DC.activate from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexClosedInput
open private costOf from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionLaws

def testAt (E : Fin n) (P : HF.Formula k) :=
  registered E (.move (atomic.translate P 0 1 2 Atomic.slots))

def licences : List (HF.Formula 7) :=
  [testAt 0 (.eq 0 1 : HF.Formula 2), testAt 0 (.imp (.eq 0 1) .bot : HF.Formula 2),
   testAt 0 (.mem 0 1 : HF.Formula 2), testAt 0 (entry 0 1 2 : HF.Formula 3),
   testAt 0 (seqFormula 0 1 2 : HF.Formula 3)]

def transportTests := licences ++ fixedTheory

theorem transportLength : transportTests.length ≤ 32 := by
  rw [transportTests,List.length_append,fixedLength]
  decide

theorem clauseSize (P : HF.Formula k) (small : depth P ≤ 120) :
    depth (atomic.translate P 0 1 2 Atomic.slots) ≤ 580 :=
  (forceDepth P _ _ _ _).trans (by omega)

private theorem costs (P : HF.Formula k) (arity : k ≤ 3) (sz : depth P ≤ 120) :
    price (testAt E P) ≤ K :=
  costOf _ (by omega) (clauseSize P sz)

theorem transportCost (p : HF.Formula 7) (hp : p ∈ transportTests) : price p ≤ K := by
  rcases List.mem_append.mp hp with h|h
  · simp only [licences,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> exact costs _ (by decide) (by decide +kernel)
  · exact fixedCost _ h

private theorem activateTests : Shared licences := by
  refine ⟨liveSeven,?_⟩
  intro p hp
  rw [Line.read_ambient]
  simp only [licences,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  all_goals rw [testAt,registered,Local.ambientRename]
  · exact Stored.grow (DC.activate (moveAtSix _ (by decide)
      (clauseSize _ (by decide)) (inForcing (.head _))))
  · exact Stored.grow (DC.activate (moveAtSix _ (by decide)
      (clauseSize _ (by decide)) (inForcing (.tail _ (.head _)))))
  · exact Stored.grow (DC.activate (moveAtSix _ (by decide)
      (clauseSize _ (by decide)) (inForcing (.tail _ (.tail _ (.head _))))))
  · exact Stored.grow (DC.activate (moveAtSix _ (by decide)
      (clauseSize _ (by decide)) (inForcing (.tail _ (.tail _ (.tail _ (.head _)))))))
  · exact Stored.grow (DC.activate (moveAtSix _ (by decide)
      (clauseSize _ (by decide +kernel)) (inForcing (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))

theorem transportPaid : Shared transportTests := Shared.append activateTests fixedPaid

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
