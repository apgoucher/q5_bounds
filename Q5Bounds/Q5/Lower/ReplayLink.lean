import Q5Bounds.Q5.Lower.Graph

/-! # The service context and the proof replay budget -/

namespace Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive MoveLive.Source

variable {V : Nat}
namespace Replay

def serviceContext (m : Nat) (j : Fin (V+1)) (rank child l : Nat) :
    Context (space m []) V where
  permit _ _ := True
  later _ _ _ _ := trivial
  replay _ _ _ _ := trivial
  holds _ s := Services tables s j rank child l
  keep _ h rows := h.keep rows

def budget (n k : Nat) := 2*k + (3*k+12)*n + 6

/-- Leave two exponentials to absorb all the costs of the replay. -/
def localLimit (n : Nat) := 2^(10^12 * (expand n + 100)^10)

theorem localRoom (n : Nat) : n+100 ≤ localLimit n := by
  have le : n ≤ expand n :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_of_lt Nat.lt_two_pow_self))
  calc
    _ ≤ expand n + 100 := Nat.add_le_add_right le _
    _ ≤ (expand n + 100)^10 := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right
        (show 0 < expand n + 100 by omega) (show 1 ≤ 10 by decide)
    _ ≤ 10^12 * (expand n + 100)^10 := Nat.le_mul_of_pos_left _ (by decide)
    _ ≤ localLimit n := Nat.le_of_lt Nat.lt_two_pow_self

private theorem times32 {x : Nat} (h : 20 ≤ x) : 32*x ≤ 2^x := by
  induction x,h using Nat.le_induction with
  | base => decide
  | succ x h ih =>
    rw [Nat.pow_succ,Nat.mul_succ,Nat.mul_two]
    exact Nat.add_le_add ih (le_trans (Nat.le_mul_of_pos_right _ (by omega)) ih)

theorem totalRoom (n : Nat) :
    cutCost (localLimit n) (budget n (localLimit n)) ≤ capCost n := by
  let t := localLimit n
  have ht : n + 100 ≤ t := localRoom n
  have big : 32*t ≤ 2^t := times32 (by omega)
  calc
    cutCost t (budget n t) ≤ 32*t*t := by
      have h := Nat.mul_le_mul (show 3*t+12 ≤ 4*t by omega) (show n ≤ t by omega)
      have hh := Nat.le_mul_of_pos_right t (show 0 < t by omega)
      rw [Nat.mul_assoc] at h ⊢
      unfold cutCost budget
      omega
    _ ≤ 2^t * 2^t := Nat.mul_le_mul big (Nat.le_of_lt Nat.lt_two_pow_self)
    _ = 2^(t+t) := (Nat.pow_add ..).symm
    _ ≤ 2^(2^t) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = capCost n := rfl

end Replay
end Q5Bounds.Q5.Lower
