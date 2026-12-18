import Mathlib.Order.MinMax
import Mathlib.Tactic.ByContra
import Q5Bounds.Compiler.Routing

/-! The stage function bounds the finite actions used below. The literal
actor in `exactHit` sends a chosen cutoff to the requested coordinate. -/
namespace LaverWA0.MoveInheritedReserve

open Q5Bounds.FiniteTable (BinaryFamily act act_mono)

private def terms : Nat → List Term
  | 0 => [.gen]
  | n+1 => .gen :: (terms n).flatMap (fun a => (terms n).map (.app a))

private theorem term_mem (t : Term) (n : Nat) : t ∈ terms n ↔ t.depth ≤ n := by
  induction n generalizing t with
  | zero => cases t <;> simp [terms,Q5Bounds.LDTerm.depth]
  | succ n ih =>
    cases t with
    | gen => simp [terms,Q5Bounds.LDTerm.depth]
    | app l r => simp [terms,Q5Bounds.LDTerm.depth,List.mem_flatMap,List.mem_map,ih]

private def maxOn (xs : List Term) (f : Term → Nat) := xs.foldr (fun t => max (f t)) 0

private theorem le_maxOn {xs : List Term} {t : Term} (h : t ∈ xs) (f : Term → Nat) :
    f t ≤ maxOn xs f := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | tail
    · exact Nat.le_max_left ..
    · exact (ih tail).trans (Nat.le_max_right ..)

/-- One coordinate beyond the current boundary and every action on it that
the source instruction may select. All the tests are in the current table. -/
def stage (A : BinaryFamily) (m D x : Nat) : Nat :=
  max (x+1) (maxOn (terms D) (fun t => act A m (t.eval (A m)) x + 1))

theorem stage_lt (A : BinaryFamily) (m D x : Nat) : x < stage A m D x := Nat.le_max_left ..

theorem acted {A : BinaryFamily} {m D x y : Nat} (t : Term) (depth : t.depth ≤ D) (under : x ≤ y) :
    act A m (t.eval (A m)) x < stage A m D y :=
  Nat.lt_of_le_of_lt (act_mono A m _ under)
    ((le_maxOn ((term_mem t D).mpr depth) (fun k => act A m (k.eval (A m)) y + 1)).trans (Nat.le_max_right ..))

def iterate (s : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => s (iterate s x n)

/-- During a split the caller is transported once, the graph composition
uses two successive actions, a grade-d body can allocate d times and
transport d times, and dispatch applies the receiver action once. -/
structure Boundaries where
  input : Nat
  graph : Nat
  saved : Nat
  active : Nat

def boundaries (s : Nat → Nat) (d index : Nat) : Boundaries :=
  let input := s index
  let graph := s (s input)
  let saved := iterate s (graph+d) d
  ⟨input,graph,saved,s saved⟩

def required (s : Nat → Nat) (d index : Nat) := (boundaries s d index).active + 1

/-- Reserve for a scoped body described by an arbitrary numerical requirement
at the destination. The destination input bound covers every intermediate
path node as well as every transported input. -/
def splitNeed (s next : Nat → Nat) (J N : Nat) : Nat :=
  let after := iterate s J N
  let b := max after (next after) + 1
  iterate s b N + 1

/-- Finite reserve requests. A split counts its own edges and retains its
whole child's profile. Alternatives are decided after allocating the reserve. -/
inductive Profile where
  | body (depth grade : Nat)
  | graph (depth grade : Nat)
  | either (left right : Profile)
  | split (edges : Nat) (child : Profile)

def Profile.need (s : Nat → Nat → Nat) : Profile → Nat → Nat
  | .body D d, J => iterate (s D) (J+d) d
  | .graph D d, J => required (s D) d J
  | .either l r, J => max (l.need s J) (r.need s J)
  | .split N c, J => splitNeed (s (2^J)) (c.need s) J N

end LaverWA0.MoveInheritedReserve

namespace LaverWA0.MoveExactCutoffAction

open Q5Bounds (FiniteTable)
open Q5Bounds.FiniteTable

/-- In the table of degree z+1, the row ending the length-2^p block
below the midpoint starts with the successive integers up to that midpoint. -/
private theorem rowPrefix (A : BinaryFamily) {p z : Nat} (lt : p < z)
    (k : Nat) (positive : 0 < k) (upto : k ≤ 2^p) :
    (A (z+1)).mul (2^z-2^p) k = 2^z-2^p+k := by
  let a := 2^z-2^p
  have hp := Nat.two_pow_pos p
  have hzp := Nat.pow_lt_pow_right (by decide : 1 < 2) lt
  have total : a+2^p = 2^z := Nat.sub_add_cancel hzp.le
  have divisor : 2^p ∣ a := Nat.dvd_sub (Nat.pow_dvd_pow 2 lt.le) (Nat.dvd_refl _)
  have room : 2^z < 2^(z+1) := Nat.pow_lt_pow_succ (by decide)
  change (A (z+1)).mul a k = a+k
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases zero : k = 0
    · subst k
      rw [(A (z+1)).mul_one,Nat.mod_eq_of_lt (by omega)]
    · obtain ⟨q,hq⟩ := (A z).exists_firstZero (a+k)
      have small := period_bound (A z) (x := a+k) (by omega) hq
      obtain ⟨s,_,qs⟩ := period_is_power_two A z (a+k) q hq
      have slt : s < p := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega : 2^s < 2^p)
      obtain ⟨q',hq'⟩ := (A (z+1)).exists_firstZero (a+k)
      have dd : q' ∣ a := by
        rcases period_stays_or_doubles (A (z+1)) (A z) hq' hq with eq | eq
        · rw [eq,qs]; exact Nat.dvd_trans (Nat.pow_dvd_pow 2 slt.le) divisor
        · rw [eq,qs, Nat.mul_comm, ←Nat.pow_succ]
          exact Nat.dvd_trans (Nat.pow_dvd_pow 2 slt) divisor
      obtain ⟨j,aj⟩ := dd
      have aligned := (A (z+1)).periodic_multiple hq'.2.1 j 1
      rw [← aj] at aligned
      rw [(A (z+1)).row_recurrence,ih (by omega) (by omega),aligned,(A (z+1)).mul_one,
        Nat.mod_eq_of_lt (by omega)]
      omega

/-- The literal actor 2^z-2^p sends p to exactly z at any degree m ≥ z. -/
theorem exactHit (A : BinaryFamily) {p z m : Nat} (lt : p < z) (cap : z ≤ m) :
    let a := 2^z-2^p
    signature m a = p ∧ act A m a p = z := by
  intro a
  have pw := Nat.pow_lt_pow_right (by decide : 1 < 2) lt
  have entry : (A (z+1)).mul a (2^p) = 2^z :=
    (rowPrefix A lt _ (Nat.two_pow_pos p) le_rfl).trans (Nat.sub_add_cancel pw.le)
  have proj := (A (z+1)).projection (A z) (Nat.pow_dvd_pow 2 (Nat.le_succ z)) a (2^p)
  rw [entry,Nat.mod_self] at proj
  have lo := (le_act_iff A m a p z cap).mpr proj.symm
  have image : act A m a p = z := by
    by_cases eq : z = m
    · exact Nat.le_antisymm ((act_le A m a p).trans_eq eq.symm) lo
    · by_contra! bad
      have hi := (le_act_iff A m a p (z+1) (by omega)).mp (by omega)
      rw [entry] at hi
      exact (Nat.ne_of_gt (Nat.two_pow_pos z)) hi
  refine ⟨?_,image⟩
  have lower := (le_signature m a p (lt.le.trans cap)).mpr
    (Nat.mod_eq_zero_of_dvd (Nat.dvd_sub (Nat.pow_dvd_pow 2 lt.le) (Nat.dvd_refl _)))
  by_contra! bad
  have fixed := fixes_below_signature A m a p (by omega)
  omega

end LaverWA0.MoveExactCutoffAction

namespace LaverWA0.MovePullRowAlignment

open Q5Bounds.FiniteTable (BinaryFamily)
open ScopeSupportFibres (Position)
open MoveReserve (through)
variable {m : Nat}

abbrev post (A : BinaryFamily) (ts : List Term) (x : Position m) : Position m :=
  through A (ts.map (·.eval (A m))) x

end LaverWA0.MovePullRowAlignment
