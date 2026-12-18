import Q5Bounds.Compiler.Budget

/-! The word attached to a pull is transported under the same list of
actions as its positions. The base records all rows of the reserve. -/
namespace LaverWA0.MovePullReplay

open Q5Bounds.FiniteTable (BinaryFamily)
open ScopeSupportFibres (Position move)
open MoveReserve (through)
open MovePullRowAlignment (post)

variable {m : Nat}

def word (A : BinaryFamily) (m : Nat) (fs : List Nat) (ts : List Term) :=
  ts.map (LaverWA0.MoveGuardedInherited.Resume.routed A m fs)

theorem square (A : BinaryFamily) (fs : List Nat) (ts : List Term) (x : Position m) :
    post A (word A m fs ts) (through A fs x) = through A fs (post A ts x) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change move A m _ (post A (word A m fs ts) (through A fs x)) = _
    rw [ih]
    exact LaverWA0.MoveGuardedInherited.Resume.atRoute A fs t _

end LaverWA0.MovePullReplay

namespace LaverWA0.MovePullFunding

open ScopeSupportFibres (Position)

/-- Numeric coordinates independent of the heap to which they will
eventually be applied. -/
structure Base (m V : Nat) where
  head : Position m
  budget : Position m
  coords : Fin (V+1) → Position m
  rows : ∀ i, coords i ≤ head
  ordered : StrictMono coords
  bounded : head ≤ budget
  inside : budget.val < m

end LaverWA0.MovePullFunding
