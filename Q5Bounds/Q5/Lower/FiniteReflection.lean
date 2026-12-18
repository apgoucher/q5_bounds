import Q5Bounds.Q5.Lower.GuardedInput
import Q5Bounds.Q5.Lower.ProofCode
import Q5Bounds.Q5.Lower.ReplayLink

/-! # Deriving witness bounds from a guarded program -/

namespace Q5Bounds.Q5.Lower.FiniteTest
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open WholenessProof (lang)

open GuardedInput (Producer)
open Replay (localLimit localRoom)

variable {T : Theory lang} {L : Nat}

/-- One code, one service entry and one grade, even for different
input proofs. -/
def ProgramFor (R : GuardedInput.Relation) (L : Nat) : Prop :=
  ∃ (rank child : Nat) (j : Fin (capCost L+1)) (code : Op),
    j.val = rank + 2 ∧ child + 2 ≤ capCost L ∧
    Producer R (capCost L) (localLimit L) rank child
      (cutCost (localLimit L+3) 18) j code

private theorem large (L : Nat) : 6 * expand L + 18 ≤ localLimit L := by
  calc
    _ ≤ 6 * (expand L + 100) := by omega
    _ ≤ 10^12 * (expand L + 100)^10 := by
      apply Nat.mul_le_mul (by decide)
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right
        (show 0 < expand L + 100 by omega) (show 1 ≤ 10 by decide)
    _ ≤ localLimit L := Nat.le_of_lt Nat.lt_two_pow_self

/-- The input proof affects only the numerical argument of the client.
The depth of that client is constant up to the length cutoff. -/
private theorem programAt {R : GuardedInput.Relation} {p : Matrix}
    (pr : ProgramFor R L) (ar : Arithmetic R)
    (rankTest : formulaRank (GuardedInput.statement R) + 12 ≤ capCost L) (hp : RawEndpoint.Bounded p) (D : Request T p)
    (small : proofSize D ≤ L)
    (answersAt : ∀ n, GuardedInput.holds R n (ProofCode.input D) → witnessed p n) : ∃ (rank child : Nat) (j : Fin (capCost L+1)) (code : Op),
      12 ≤ capCost L ∧ formulaRank (NumericalEndpoint.translate p) + 1 ≤ capCost L ∧
      j.val = rank + 2 ∧ child + 2 ≤ capCost L ∧ localLimit L + 3 ≤ capCost L ∧
      ProgramAt p (capCost L) (localLimit L+3) rank child j code := by
  obtain ⟨rank,child,j,code,atRank,sub,producer⟩ := pr
  let z := ProofCode.input D
  have room : localLimit L + 3 ≤ capCost L := by
    have h := Replay.totalRoom L
    unfold cutCost at h
    omega
  have growth : L ≤ expand L :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_of_lt Nat.lt_two_pow_self))
  have size : z ≤ expand L := (ProofCode.input_le hp D).trans (expand_mono small)
  have fit := large L
  have low := localRoom L
  have depth : GuardedInput.grade (localLimit L) z = localLimit L + 3 := by
    unfold GuardedInput.grade cutCost
    rw [max_eq_left ((Nat.add_le_add_right (Nat.mul_le_mul_left 6 size) 18).trans fit)]
  have rankGoal := Clock.rankBound hp D
  have widths : GuardedInput.width R p ≤ capCost L := by
    unfold GuardedInput.width; omega
  have installed : Producer R (capCost L) (localLimit L) rank child
      (cutCost (GuardedInput.grade (localLimit L) z) 18) j code := by
    rw [depth]
    exact producer
  have prg := GuardedInput.programAt (z := z) hp ar answersAt widths installed
  rw [depth] at prg
  exact ⟨rank,child,j,_,by omega,by omega,atRank,sub,room,prg⟩

/-- The evaluator needs only soundness at the actual input codes. The
    program and its grade are chosen before the proof arrives. -/
theorem boundFor {R : GuardedInput.Relation}
    (h : ∃ d, 32 ≤ period d 1) (len : L ≤ symbolLimit) (pr : ProgramFor R L)
    (ar : Arithmetic R) (rankTest : formulaRank (GuardedInput.statement R) + 12 ≤ capCost L)
    (correct : ∀ {p : Matrix}, RawEndpoint.Bounded p → ∀ D : Request T p, proofSize D ≤ L →
      ∀ n, GuardedInput.holds R n (ProofCode.input D) → witnessed p n) :
    WitnessBound T (q5 h) L := by
  intro p hp D short
  obtain ⟨_,_,_,_,wide,rank,entry,sub,cost,prg⟩ :=
    programAt pr ar rankTest hp D short (correct hp D short)
  exact prg.witnessAt hp wide rank entry sub (cost_up_to len le_rfl cost) (firstTable h)

end Q5Bounds.Q5.Lower.FiniteTest
