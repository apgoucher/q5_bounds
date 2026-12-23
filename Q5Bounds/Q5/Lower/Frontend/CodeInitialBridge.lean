import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusion
import Q5Bounds.Q5.Lower.Frontend.CodeInitialCheapSeven
import Q5Bounds.Q5.Lower.Frontend.CodeSetReplayShared

/-! # Pay for the graph laws once before entering the exclusion argument -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction.Quot
open CodeInduction
open RawUnion (Idx)
open Graph (up)
open GraphKit (ambient rankFormula levelFormula singleFormula Clause)
open GraphKit.Premise (atIndex)
open RawAccessibleNames (guard)
open Measure.Pinned (binary registered)
open VonNeumannArithmetic (entry andF functional)
open SetArithmetic (rename two)
open Force (Pf K get)
open Order.Compose (sub)
open Stored (D)
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow

open Source.Forcing.Realize.Critical
open GraphKit.Orders (carrierF edgeF)
open Hierarchy.FirstHead (bad)

private def rejection : HF.Formula 1 := (VonNeumannArithmetic.ex container).imp .bot

private theorem readFailureAux {n} {F : Ctx} (x : Fin n) (ρ : Fin n → Raw F) (p : HF.Formula 1) :
    ambient ((rename (fun _ => x) p).imp .bot) ρ = ambient (p.imp .bot) (fun _ => ρ x) := by
  rw [ambient,Local.ambientRename]
  rfl

private theorem readFailure {n} {F : Ctx} (x : Fin n) (ρ : Fin n → Raw F) :
    ambient ((bad x).imp .bot) ρ = ambient rejection (fun _ => ρ x) :=
  readFailureAux x ρ (VonNeumannArithmetic.ex container)

private theorem finishUp {d : Nat} (b : D scope (atGraph kappa rejection) d)
    (bd : d + 4 ≤ ceiling) : Exclusion := by
  have u := (liftAtGraph ((liftAtGraph b).weaken (recordAt edgeF kappa))).weaken
    (recordAt carrierF (up kappa))
  rw [Exclusion,readFailure]
  exact u.enlarge le_rfl bd

private theorem arithmetic {n : Nat} (l : n ≤ 2^240) :
    max (2^253+2^243) (1000000 + 2^252) + 3*n + 4 ≤ ceiling := by
  unfold ceiling
  omega

private theorem smallGoalAux (p : HF.Formula 7) (b : GraphKit.depth p ≤ 623) :
    price (p.imp .bot) ≤ K := by
  rw [price,GraphKit.depth,GraphKit.depth]
  unfold K
  omega

private theorem smallGoal : price ((bad (5 : Fin 7)).imp .bot) ≤ K :=
  smallGoalAux _ (Hierarchy.FirstHead.badDepth _)

private theorem applyBound {d : Nat} (a : D scope
    (Line.read ((bad 5).imp .bot) (nm ∘ seven)) d) (l : d + 4 ≤ ceiling) : Exclusion := by
  rw [Line.read_ambient,readFailure] at a
  exact finishUp a l

private theorem moveUp {Θ : List (HF.Formula 7)}
    (s : Shared Θ) (cost : ∀ p ∈ Θ, price p ≤ K) (len : Θ.length ≤ 2^240)
    (h : Pf Θ ((bad 5).imp .bot) (2^252)) : Exclusion :=
  applyBound (h.transportShared le_rfl s cheapSeven cost smallGoal) (arithmetic len)

/-- A local refutation in the world containing the eight actual witnesses
suffices. The earlier carrier and relation names play no role in this step. -/
theorem Exclusion.ofChallenge {Φ : List (HF.Formula 7)}
    (s : Shared Φ) (cost : ∀ p ∈ Φ, price p ≤ K) (len : Φ.length ≤ 2^239)
    (stable : Exclusion.Stable Φ) (challenge : Exclusion.Challenge Φ) : Exclusion := by
  obtain ⟨Θ,n,h,t,c⟩ := assembleBounded
  refine moveUp (Shared.append (Shared.append Exclusion.paid s) t) ?_ ?_ (Exclusion.pure c stable challenge)
  · intro p hp
    rcases List.mem_append.mp hp with h'|h'
    · exact (List.mem_append.mp h').elim (Exclusion.priceTests 0 p) (cost p)
    · exact h p h'
  · have l : (Exclusion.testsAt (0 : Fin 7)).length = 3 := rfl
    rw [List.length_append,List.length_append]
    omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
