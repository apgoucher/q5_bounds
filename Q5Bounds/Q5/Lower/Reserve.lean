import Q5Bounds.Q5.Lower.GridBase
import Q5Bounds.Compiler.Worlds

/-!
# Funding an ordinary allocation by a finite grid

For width V we use rows 0 through V, one budget point, and d extra
points. A saved callback keeps its own prefix. The running command
uses the image of a prefix under a critical orbit from the grid.
-/

namespace Q5Bounds.Q5.Lower

open FiniteTable LaverWA0
open ScopeSupportFibres (Position move)
open MovePullFunding (Base)
open MoveEntryReserve (Image Save idle)

variable {A : BinaryFamily} {m V d L R n : Nat} {x : Nat → Nat} {s t : Base m V}

/-- The last index used by a frame, including its budget. -/
def last (V d : Nat) := V + 1 + d

structure Layout (A : BinaryFamily) (d : Nat) (s : Base m V) (x : Nat → Nat) : Prop where
  grid : Grid A m (last V d) x
  rows : ∀ i, (s.coords i).val = x i.val
  head : s.head.val = x V
  budget : s.budget.val = x (last V d)

def Reserve (A : BinaryFamily) (d : Nat) (s : Base m V) := ∃ x, Layout A d s x

/-- Discard spare points without changing the actual budget or the rows
used by the caller and its saved references. -/
theorem Reserve.shorten {e : Nat} (money : Reserve A d s) (le : e ≤ d) :
    Reserve A e s := by
  obtain ⟨x,g⟩ := money
  let f (i : Nat) := if i = last V e then last V d else i
  have inc {i j : Nat} (ij : i < j) (fit : j ≤ last V e) : f i < f j := by
    unfold f last at *
    split <;> split <;> omega
  have eq : f (last V e) = last V d := if_pos rfl
  have fix {i} (hi : i ≤ V) : f i = i := if_neg (by unfold last; omega)
  refine ⟨_,g.grid.select f inc eq.le,?_,?_,?_⟩
  · intro i
    rw [fix (Nat.le_of_lt_succ i.isLt),g.rows]
  · rw [fix (Nat.le_refl V),g.head]
  · rw [eq,g.budget]

def Grid.frame (g : Grid A m (last V d) x) : Base m V where
  head := ⟨x V, Nat.lt_succ_of_lt (g.live (by unfold last; omega))⟩
  budget := ⟨x (last V d), Nat.lt_succ_of_lt g.cap⟩
  coords i := ⟨x i.val, Nat.lt_succ_of_lt (g.live (by unfold last; omega))⟩
  rows i := g.mono (Nat.le_of_lt_succ i.isLt) (by unfold last; omega)
  ordered := fun _ _ lt => g.strict (Fin.lt_def.mp lt) (by unfold last; omega)
  bounded := g.mono (by unfold last; omega) le_rfl
  inside := g.cap

theorem Grid.reserve (g : Grid A m (last V d) x) : Reserve A d g.frame :=
  ⟨x,g,fun _ => rfl,rfl,rfl⟩

private def travel (A : BinaryFamily) (m : Nat) (fs : List Nat) (p : Nat) :=
  fs.foldr (act A m) p

private theorem val_through (A : BinaryFamily) (fs : List Nat) (p : Position m) :
    (MoveReserve.through A fs p).val = travel A m fs p.val := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change act A m f (MoveReserve.through A fs p).val = act A m f (travel A m fs p.val)
    rw [ih]

private theorem travel_le (A : BinaryFamily) (fs : List Nat) {p : Nat} (hp : p ≤ m) :
    travel A m fs p ≤ m := by
  cases fs with
  | nil => exact hp
  | cons f fs => exact act_le A m f (travel A m fs p)

theorem Reserve.keep {fs : List Nat} (funds : Reserve A d s) (h : Image A fs s t) :
    Reserve A d t := by
  obtain ⟨x,l⟩ := funds
  have ht : travel A m fs (x (last V d)) < m := by
    rw [← l.budget, ← val_through, ← h.budget]
    exact t.inside
  have step (gs : List Nat) (ok : travel A m gs (x (last V d)) < m) :
      Grid A m (last V d) (fun i => travel A m gs (x i)) := by
    induction gs with
    | nil => exact l.grid
    | cons f gs ih =>
      have low := le_act A m f _ (travel_le A gs l.grid.cap.le)
      exact (ih (low.trans_lt ok)).map f ok
  refine ⟨_, step fs ht, ?_, ?_, ?_⟩
  · intro i
    rw [h.row, val_through, l.rows]
  · rw [h.head, val_through, l.head]
  · rw [h.budget, val_through, l.budget]

/-- The evaluator records a profile at the allocation site. The
grid-based proof separately retains the full child reserve. -/
theorem idlePaid (A : BinaryFamily) (s : Base m V) : MoveEntryReserve.Paid A idle s :=
  ⟨s, [], Image.id s, s.bounded, trivial⟩

def cutCost (L R : Nat) := max L R + 3

theorem Reserve.save (funds : Reserve A (cutCost L R) s) (i : Fin (V+1)) :
    ∃ t u a, Save A s t u i a idle idle (fun _ => True) ∧ Reserve A L t ∧ Reserve A R u := by
  obtain ⟨x,l⟩ := funds
  let n := last V (max L R)
  have len : last V (cutCost L R) = n + 3 := by unfold n last cutCost; omega
  have hi : i.val < n + 1 := by unfold n last; omega
  have hL : last V L ≤ n := by unfold n last; omega
  have hR : last V R ≤ n := by unfold n last; omega
  obtain ⟨a, crit, hit, step, _⟩ :=
    l.grid.four hi (Nat.lt_succ_self _) (Nat.lt_succ_self _) len.ge
  have c_lt := l.grid.strict (show n + 2 < last V (cutCost L R) by omega) le_rfl
  have below : act A m a (x (last V L)) < x (n+2) := by
    have h := act_strict_below_cap A m a _ _
      (l.grid.strict (show last V L < n+1 by omega) (by omega))
      (by rw [step]; exact l.grid.live (by omega))
    rwa [step] at h
  let run := (l.grid.restrict (k := last V L) (by omega)).map a
    (below.trans (l.grid.live (by omega)))
  let held := l.grid.restrict (k := last V R) (by omega)
  refine ⟨run.frame, held.frame, a, ?_, run.reserve, held.reserve⟩
  refine ⟨idlePaid _ _, idlePaid _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change act A m a (x (last V L)) < s.budget.val
    rw [l.budget]
    exact below.trans c_lt
  · change x (last V R) < act A m a (x i.val)
    rw [hit]
    exact l.grid.strict (by omega) (by omega)
  · intro j
    exact Fin.ext (l.rows j).symm
  · intro j
    exact Fin.ext (congrArg (act A m a) (l.rows j).symm)
  · intro j hj
    apply Fin.ext
    exact fixes_below_signature A m a _ (by rw [crit]; exact l.grid.strict (Fin.lt_def.mp hj) (by omega))
  · exact crit.trans (l.rows i).symm

end Q5Bounds.Q5.Lower
