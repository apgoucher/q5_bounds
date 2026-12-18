import Q5Bounds.Compiler.Owners

/-! Accessibility after saving a callback, and the alignment used to open
a membership receipt. The two decoder routes can differ. -/
namespace LaverWA0.MoveLive

open CutoffCompactness
open Q5Bounds.FiniteTable (BinaryFamily signature)
open ScopeSupportFibres (Position move)
open MoveReserve (rebase square through_mono)
open MovePullFunding (Base)
open MoveEntryOwner (Obj Value Within)
open MoveEntryDecoder (VectorAt Handle Decoded)
open MoveEntryReserve (image Image Save)
open MoveStructuralCutTransport (Program)
open MoveEntryPort (Rows)
open MoveEntryTwiceTrace (Entry)

variable {m V : Nat} {A : BinaryFamily} {s t u : Base m V} {i : Fin (V+1)}
  {a b g : Nat} {r : Nat} {q : VectorAt m V} {L R : Program} {x : Obj m}

theorem lower (push : Save A s t u i g L R (fun _ => True)) :
    (s.coords 0).val ≤ signature m g := by
  rw [push.critical]
  exact s.ordered.monotone (Fin.zero_le _)

theorem after (push : Save A s t u i g L R (fun _ => True)) (h : Within (s.coords 0) x) :
    Within (t.coords 0) x := by
  have rows : Rows A [g] s t V := fun j _ => push.leftRows j
  have good := rows.live (X := MoveEntryOwner.obj A m) (x := x) h
  rw [(MoveEntryOwner.obj A m).fix (x := x) h g (lower push)] at good
  exact good

/-- The annotation on a marked value does not require any recursive
evidence. Captured parameters keep their own, stricter bound. -/
theorem raise {i : Kind} {z : Value m i} {p r : Position m} (h : Within p z) (le : p ≤ r) :
    Within r z := by
  induction z with
  | number => trivial
  | raw => exact fun _ e => lt_of_lt_of_le (h _ e) le
  | graph => exact lt_of_lt_of_le h le
  | marked => exact ⟨fun j => lt_of_lt_of_le (h.1 j) le,h.2⟩
  | classOf _ _ ih => exact fun j => ih j (h j)

/-- Align the actual callback and the private field by different routes.
The callback action fixes the whole active raw environment. -/
theorem relay (key : Handle A q r s a) (saved : Decoded A q r u b)
    (edge : u.budget < s.coords 0) (slot : Entry s t i) (rank : i.val = r+1) :
    ∃ (f : Nat) (w : Base m V), Image A [f] t w ∧ w.budget < s.budget ∧
      signature m f = (s.coords 0).val ∧ Rows A [a] u w r := by
  let f := rebase A m [a] b
  have agree (j : Fin (V+1)) (hj : j.val ≤ r+1) :
      move A m f (s.coords j) = move A m a (u.coords j) := by
    rw [key.row j hj,saved.row j hj]
    exact square A [a] b (q j)
  obtain ⟨j,_,spare⟩ := key.spare
  have under : move A m f t.budget < s.budget := by
    apply lt_of_le_of_lt (through_mono A [f] slot.edge.le)
    change move A m f (s.coords i) < _
    rw [agree i rank.le]
    exact lt_of_le_of_lt (through_mono A [a] (((u.rows i).trans u.bounded).trans edge.le))
      (spare.trans_le ((s.rows j).trans s.bounded))
  obtain ⟨w,eq⟩ := image t [f] (A := A) (Nat.lt_trans under s.inside)
  refine ⟨f,w,eq,by rw [eq.budget]; exact under,?_,?_⟩
  · rw [key.row 0 (Nat.zero_le _)]
    exact MoveDecodedReserve.signatureAfter [a] b _ saved.crit
  · intro k hk
    rw [eq.row,← slot.low k (Fin.lt_def.mpr (by omega))]
    exact agree k (by omega)

end LaverWA0.MoveLive
