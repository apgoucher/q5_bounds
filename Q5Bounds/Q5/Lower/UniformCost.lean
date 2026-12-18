import Q5Bounds.Q5.Lower.GraphClauses
import Q5Bounds.Q5.Lower.UniformCut

/-! # The graph test budget and the answer relation -/

namespace Q5Bounds.Q5.Lower.Fixed
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus GraphKit
open NumericalEndpoint (translate)
open Replay (localLimit)

theorem margin (n : Nat) : 10000 + 1024*n ≤ localLimit n := by
  have le : n ≤ expand n :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_of_lt Nat.lt_two_pow_self))
  have room : expand n + 100 ≤ (expand n + 100)^10 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right
      (show 0 < expand n + 100 by omega) (show 1 ≤ 10 by decide)
  exact Nat.le_trans (by omega : 10000 + 1024*n ≤ 10^12 * (expand n + 100)^10)
    (Nat.le_of_lt Nat.lt_two_pow_self)

structure Fits (cs : List Clause) (L : Nat) : Prop where
  length : cs.length ≤ L
  clauses : ∀ c ∈ cs, c.complexity ≤ L ∧ c.arity ≤ L

def Answers (T : Theory WholenessProof.lang) (R : Check) :=
  ∀ {p : Matrix}, RawEndpoint.Bounded p → ∀ D : Request T p,
    ∀ n, GuardedInput.holds (translate R) n (ProofCode.input D) → witnessed p n

end Q5Bounds.Q5.Lower.Fixed
