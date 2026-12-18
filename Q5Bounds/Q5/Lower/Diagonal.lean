import Q5Bounds.Q5.Lower.FiniteTypes
import Q5Bounds.Q5.Lower.GridCost

/-! # Higher-type iteration in one four-point grid

For each type we leave one point below the input coordinate as a
pivot, and two points after the endomorphism's bound for a line.
The input of the final numerical application determines its length. -/
namespace Q5Bounds.Q5.Lower.Hierarchy
open FiniteTable

def idx (i : Nat) := 124 + 3*i
def coords (x : Nat → Nat) (i : Nat) := x (idx i)

variable {A : BinaryFamily} {m N n i : Nat} {x : Nat → Nat}

private theorem loop {F : Obj (i+1)} (g : GridSeed A m (idx (i+2)) x)
    (h : Good A m (i+1) F (coords x) (coords x (i+1))) (small : n < coords x 0)
    {a : Obj i} (arg : Good A m i a (coords x) (coords x i)) :
    Good A m i ((F : Obj i → Obj i)^[n+1] a) (coords x) (coords x (i+2)) := by
  obtain ⟨t,z,line,room,last⟩ := g.longLine (i := idx i - 1) (j := idx (i+1))
    (by unfold idx; omega) (by unfold idx; omega) (by unfold idx; omega) (by unfold idx; omega)
  have lo : 1 < x (idx i - 1) :=
    Nat.lt_of_lt_of_le (by unfold idx; omega) (g.index_le (by unfold idx; omega))
  have fixed (j) (p : j < i) : coords x j < x (idx i - 1) :=
    g.strict (by unfold idx; omega) (by unfold idx; omega)
  have root : x (idx i - 1) ≤ coords x i := g.mono (Nat.sub_le ..) (by unfold idx; omega)
  have pre : coords x (i+1) ≤ x (idx (i+1)+1) :=
    g.mono (by omega) (by unfold idx; omega)
  have count : n+1 ≤ t := Nat.le_trans small
    ((g.mono (show idx 0 ≤ idx (i+1) by unfold idx; omega) (by unfold idx; omega)).trans room)
  exact (h.along line lo fixed root pre
    (arg.widen (g.mono (by unfold idx; omega) (by unfold idx; omega))) count).widen
    (last.trans (g.mono (by unfold idx; omega) le_rfl))

private theorem iter {F : Obj (i+1)} (g : GridSeed A m (idx (i+2)) x)
    (h : Good A m (i+1) F (coords x) (coords x (i+1))) (small : n < coords x 0) :
    Good A m (i+1) ((F : Obj i → Obj i)^[n+1]) (coords x) (coords x (i+2)) := by
  erw [Good]
  intro e p live a arg
  have g' := g.image e p.1 p.2 live
  have sm := Nat.lt_of_lt_of_le small
    (le_act A m e (coords x 0) (g.toGrid.live (by unfold idx; omega)).le)
  exact loop g' (h.map p) sm arg

theorem step_bound (g : GridSeed A m (idx (i+2)) x) :
    Good A m (i+2) (step i) (coords x) (coords x (i+2)) := by
  erw [Good]
  intro e p live F h
  have g' := g.image e p.1 p.2 live
  have lo : 1 < m :=
    Nat.lt_of_le_of_lt ((show 1 ≤ idx (i+2) by unfold idx; omega).trans (g.index_le le_rfl)) g.cap
  apply Good.diagonal (E := fun n => (F : Obj i → Obj i)^[n+1]) lo
  · intro k hk
    exact g'.mono (show idx k ≤ idx (i+2) by unfold idx; omega) le_rfl
  intro f q live' n hn
  exact iter (g'.image f q.1 q.2 live') (h.map q) hn

private theorem successor (g : GridSeed A m N x) (fit : idx 1 ≤ N) :
    Good A m 1 Nat.succ (coords x) (coords x 1) := by
  erw [Good]
  intro e p live a arg
  erw [Good] at arg ⊢
  have lt := act_strict_below_cap A m e _ _ (g.strict (by decide : idx 0 < idx 1) fit) live
  have less : Nat.succ a < act A m e (coords x 1) := Nat.lt_of_le_of_lt arg.1 lt
  exact ⟨less,less.trans live⟩
private theorem finish (g : GridSeed A m N x) (fit : idx (i+2) ≤ N)
    {F : Obj (i+2)} (h : Good A m (i+2) F (coords x) (x N)) (small : n < coords x 0) :
    cascade i F n < x N := by
  have live (j : Nat) (hj : j ≤ i+1) : coords x j < m :=
    g.toGrid.live (by unfold idx at *; omega)
  have lo : 1 < m := Nat.lt_of_le_of_lt
    ((show 1 ≤ idx (i+2) by unfold idx; omega).trans (g.index_le fit)) (g.toGrid.live fit)
  induction i with
  | zero =>
    have final := h.enter lo g.cap live (successor g (by unfold idx at *; omega))
    have arg : Good A m 0 n (coords x) (coords x 0) := by
      erw [Good]
      exact ⟨small,small.trans (live 0 (by decide))⟩
    have done := final.enter lo g.cap (fun j hj => live j (by omega)) arg
    rw [Good] at done
    exact done.1
  | succ i ih =>
    have next : idx (i+2) ≤ N := by unfold idx at *; omega
    exact ih next (h.enter lo g.cap live (step_bound (g.trim next)))
      (fun j hj => live j (by omega))

theorem level_lt (g : GridSeed A m N x) (fit : idx (i+2) ≤ N) (small : n < coords x 0) :
    level i n < x N :=
  finish g fit ((step_bound (g.trim fit)).widen (g.mono fit le_rfl)) small

end Q5Bounds.Q5.Lower.Hierarchy
