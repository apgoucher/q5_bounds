import Q5Bounds.Q5.Lower.GraphOuter

/-! # Space for the shared graph tests

The nine setup tests add at most 54 to the maximum of the user's
test size and a fixed constant. This fits the local compiler budget
without evaluating the numerical allowance.
-/
namespace Q5Bounds.Q5.Lower.GraphKit

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open ScopedFinite.OuterScheme (schemeRank proofCost price weight)
open Replay (localLimit)

theorem size_append (ts us : List Test) :
    size (ts ++ us) ≤ max (size ts) (size us) + 6 * ts.length := by
  induction ts with
  | nil => simp [size]
  | cons t ts ih =>
    rw [List.cons_append,size,size,List.length_cons]
    omega

theorem essentials_bound : size essentials ≤ 200 := by decide +kernel

theorem outer_bound : Outer.test.size ≤ 1000 := by
  have rank := schemeRank Outer.subject Outer.desc [Outer.binary]
  have paid := proofCost (K := []) (Γ := []) Outer.subject Outer.desc [Outer.binary]
  have wt : weight Outer.desc [Outer.binary] ≤ 32 := by decide +kernel
  rw [price,List.length_singleton] at paid
  simp only [Outer.test,Test.size,Test.amount,ScopedFinite.cost,Test.statement,Formula.forallFreeTop,
    Formula.abstractFreeTop,formulaRank,formulaRank_subst]
  generalize hc : ScopedFinite.cost _ = z at paid
  erw [hc]
  omega

theorem standard_bound (ts : List Test) :
    size (standard ts) ≤ max 1000 (size ts) + 54 := by
  refine (size_append essentials (Outer.test::ts)).trans ?_
  rw [size,show essentials.length = 8 from rfl]
  have := outer_bound
  have := essentials_bound
  omega

theorem standard_fits {ts : List Test} {L : Nat} (fit : size ts ≤ L) :
    size (standard ts) + 24 ≤ localLimit L := by
  have reserve : 1000 + 100 ≤ localLimit L := by
    refine Nat.le_trans (by decide : 1000 + 100 ≤ 2^11) (Nat.pow_le_pow_right (by decide) ?_)
    exact Nat.le_trans (by decide : 11 ≤ 10^12)
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  have budget := Replay.localRoom L
  have bound := standard_bound ts
  omega

end Q5Bounds.Q5.Lower.GraphKit
