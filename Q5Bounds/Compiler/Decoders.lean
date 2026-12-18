import Mathlib.Data.Fin.Tuple.Basic
import Q5Bounds.Compiler.Owners

/-! A nested name retains the old working vector and descriptor
parameters. Its membership guard is the old parent's boundary p.
The decoder is critical at p, even when p is below every working row. -/
namespace LaverWA0.MoveLiveNest

open Q5Bounds.FiniteTable (BinaryFamily signature)
open ScopeSupportFibres (Position move)
open MoveReserve (through through_mono through_gap_iff rebase square)
open MovePullFunding (Base)
open MoveStructuralCutTransport (Program)
open MoveEntryReserve (Credit)
open MoveEntryPort (Rows Space routed)
open MoveEntryDecoder (VectorAt moved)
open MoveLive (high)

variable {A : BinaryFamily} {m V r : Nat} {s t : Base m V}
    {p : Position m} {q : VectorAt m V} {L : Program} {a : Nat}
    {permit : List Nat → Prop}

/-- A single decoder works on the whole lower prefix. The spare row
covers the decoder's second image of the first working row. -/
structure Handle (A : BinaryFamily) (p : Position m) (q : VectorAt m V)
    (r : Nat) (s : Base m V) (a : Nat) : Prop where
  crit : signature m a = p.val
  row : ∀ i : Fin (V+1), i.val ≤ r+1 → s.coords i = move A m a (q i)
  spare : ∃ j : Fin (V+1), r+2 ≤ j.val ∧ move A m a (s.coords 0) < s.coords j

theorem Handle.keep {fs : List Nat} (h : Handle A p q r s a)
    (rows : Rows A fs s t V) :
    Handle A (through A fs p) (moved A fs q) r t (rebase A m fs a) := by
  refine ⟨MoveDecodedReserve.signatureAfter fs a p h.crit,?_,?_⟩
  · intro i hi
    rw [rows i (Nat.le_of_lt_succ i.isLt),h.row i hi]
    exact (square A fs a (q i)).symm
  · obtain ⟨j,hj,room⟩ := h.spare
    refine ⟨j,hj,?_⟩
    rw [rows j (Nat.le_of_lt_succ j.isLt),rows 0 (Nat.zero_le _),square]
    apply (through_gap_iff A fs room).2
    apply Nat.lt_of_le_of_lt (through_mono A fs room.le)
    rw [← rows j (Nat.le_of_lt_succ j.isLt)]
    exact Nat.lt_of_le_of_lt ((t.rows j).trans t.bounded) t.inside

def origin (A : BinaryFamily) (p : Position m) (fs : List Nat) : Prop :=
  ∃ z, p = through A fs z

def replay (A : BinaryFamily) (m : Nat) (a : Nat) (fs : List Nat) : Prop :=
  ∃ term, routed A m fs [term] = [a]

/-- The second push may change high rows while acting trivially on
every old parameter after the first transport. The fresh declaration
uses p as guard and s.coords as its own saved vector. -/
structure Allocation (A : BinaryFamily) (r : Nat) (L : Program)
    (permit : List Nat → Prop) (s t : Base m V) (p : Position m) (f g : Nat) : Prop where
  drop : t.budget < s.budget
  rows : Rows A [g,f] s t V
  key : Handle A p s.coords r t f
  above : s.head < move A m f p
  below : move A m f p ≤ t.coords 0
  upper : (t.coords 0).val ≤ signature m g
  highUpper : (t.coords (high V)).val ≤ signature m g
  spare : ∃ (j : Fin (V+1)) (b : Position m), j.val = r+2 ∧ b < t.coords j ∧
    ∀ i : Fin (V+1), i.val ≤ r+1 → move A m f (t.coords i) < b
  paid : Credit A L t (fun fs => permit fs ∧ origin A p fs ∧ replay A m f fs)

variable {f g : Nat}

theorem Allocation.liveHigh {X : Space A m} {x : X.carrier}
    (h : Allocation A r L permit s t p f g) (ok : X.live x (s.coords (high V))) :
    X.live (X.act [f] x) (t.coords (high V)) := by
  have source := h.key.row (high V) (by change min 1 V ≤ r+1; omega)
  rw [source]
  refine X.keep ok [f] ?_
  change (move A m f (s.coords (high V))).val < m
  rw [← source]
  exact Nat.lt_of_le_of_lt ((t.rows _).trans t.bounded) t.inside

theorem Allocation.agreeHigh {X : Space A m} {x : X.carrier}
    (h : Allocation A r L permit s t p f g) (ok : X.live x (s.coords (high V))) :
    X.act [g,f] x = X.act [f] x := by
  rw [show [g,f] = [g] ++ [f] from rfl,X.append]
  exact X.fix (h.liveHigh ok) g h.highUpper

end LaverWA0.MoveLiveNest

/-! Reserve the last coordinate of a nested name for the member guard.
The first remains the bound for all captures, including later classes.
Every previously allocated handle in the context is transported on the
same route as the context and caller. -/
namespace LaverWA0.MoveLiveNest

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open Q5Bounds.FiniteTable (BinaryFamily signature)
open ScopeSupportFibres (Position move)
open MoveReserve (through through_mono rebase square)
open MoveEntryOwner (Value Obj Tuple Within rename env obj)
open MovePullFunding (Base)
open MoveEntryPort (Rows)
open MoveEntryReserve (Credit Image image)
open MoveEntryDecoder (VectorAt moved)
open MoveEntryTwiceTrace (Entry)
open MoveStructuralCutTransport (Program)
open MoveLive (high)

variable {A : BinaryFamily} {m V r : Nat} {s t u : Base m V}
    {p : Position m} {q : VectorAt m V} {L : Program} {a b f g : Nat}
    {F : Ctx} {σ : Tuple m F} {D : Desc F} {x : Obj m}
    {permit : List Nat → Prop}

/-- The middle rows encode the decoder. The first coordinate bounds
the captured assignment, and the last controls membership. -/
def vector (p : Position m) (q : VectorAt m V) : VectorAt m (V+2) :=
  Fin.cons (α := fun _ => Position m) (q (high V)) (Fin.snoc q p)

theorem vector_first : vector p q 0 = q (high V) := by
  simp [vector]

theorem vector_last : vector p q (Fin.last _) = p := by
  change vector p q (Fin.last (V+1)).succ = _
  simp [vector]

theorem vector_row (i : Fin (V+1)) : vector p q i.castSucc.succ = q i := by simp [vector]

def nested (p : Position m) (q : VectorAt m V) (D : Desc F) (σ : Tuple m F) :=
  Value.marked (vector p q) D σ

theorem rename_nested (A : BinaryFamily) (fs : List Nat) :
    rename A fs (nested p q D σ) =
      nested (through A fs p) (moved A fs q) D ((env A m F).act fs σ) := by
  unfold nested
  rw [MoveEntryOwner.rename_owner]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => simp only [vector_first,moved]
  | succ i => cases i using Fin.lastCases <;> simp [vector,moved]

theorem recover {p' : Position m} {q' : VectorAt m V} {τ : Tuple m F}
    (same : nested p q D σ = nested p' q' D τ) :
    p = p' ∧ q = q' ∧ Eq (α := Tuple m F) σ τ := by
  simp only [nested,Value.marked.injEq,heq_eq_eq] at same
  have hv := same.2.2.1
  refine ⟨by simpa only [vector_last] using congrFun hv (Fin.last _),?_,same.2.2.2.2⟩
  funext i
  simpa only [vector_row] using congrFun hv i.castSucc.succ

theorem nested_live {h : Position m} (lt : p < h) (fit : ∀ i, q i < h)
    (caps : ∀ {i} (j : Variable F i), Within (q (high V)) (σ j)) :
    Within h (nested p q D σ) := by
  refine ⟨?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => rw [vector_first]; exact fit _
    | succ i =>
      cases i using Fin.lastCases with
      | last => simpa [vector] using lt
      | cast i => simpa only [vector_row] using fit i
  · rw [vector_first]
    exact caps

/-- Renaming a captured class commutes with rebasing its decoder.
The same equation holds for raw names, recursively through their
captures, and for a graph's public key. -/
theorem rename_rebase {i : Kind} (A : BinaryFamily) (fs : List Nat) (a : Nat)
    (x : Value m i) :
    rename A [rebase A m fs a] (rename A fs x) = rename A fs (rename A [a] x) := by
  induction x with
  | number => rfl
  | raw u =>
    apply congrArg Value.raw
    cases u with
    | numeral => rfl
    | cutoff p => exact congrArg ScopeSupportFibres.Name.cutoff (square A fs a p)
    | slice q n k =>
      cases q with
      | none => rfl
      | some p => exact congrArg (fun t => ScopeSupportFibres.Name.slice (some t) n k) (square A fs a p)
  | graph k => exact congrArg Value.graph (MoveGraphRadiusKey.route_square A fs a k)
  | marked q D σ ih =>
    simp only [rename]
    congr 1
    · funext j; exact square A fs a _
    · funext s j; exact ih j
  | classOf D σ ih =>
    simp only [rename]
    congr 1
    funext s j; exact ih j

theorem env_rebase (A : BinaryFamily) (fs : List Nat) (a : Nat) (σ : Tuple m F) :
    let X := env A m F
    Eq (α := Tuple m F) (X.act [rebase A m fs a] (X.act fs σ)) (X.act fs (X.act [a] σ)) := by
  intro X
  funext i j
  exact rename_rebase A fs a _

/-- The token keeps only the decoding rows. The spare belongs to
the opener, whose capture and lookup routes may be entirely different. -/
structure Saved (A : BinaryFamily) (p : Position m) (q : VectorAt m V)
    (r : Nat) (u : Base m V) (b : Nat) : Prop where
  crit : signature m b = p.val
  row : ∀ i : Fin (V+1), i.val ≤ r+1 → u.coords i = move A m b (q i)

theorem Saved.keep {fs : List Nat} (h : Saved A p q r u b)
    (rows : Rows A fs u t (r+1)) :
    Saved A (through A fs p) (moved A fs q) r t (rebase A m fs b) := by
  refine ⟨MoveDecodedReserve.signatureAfter fs b p h.crit,?_⟩
  intro i hi
  rw [rows i hi,h.row i hi]
  exact (square A fs b (q i)).symm

/-- At an opening, the private field moves by a and the caller by a*b.
The last two equations concern all captured parameters, including
those created too late to fit below p. -/
theorem relay {i : Fin (V+1)} (key : Handle A p q r s a) (saved : Saved A p q r u b)
    (edge : u.budget < s.coords 0) (slot : Entry s t i) (rank : i.val = r+1)
    (x : Obj m) (guard : Within p x) (σ : Tuple m F) :
    let f := rebase A m [a] b
    let X := env A m F
    ∃ w, Image A [f] t w ∧ w.budget < s.budget ∧ Rows A [a] u w r ∧
      rename A [f] x = rename A [a] x ∧
      Eq (α := Tuple m F) (X.act [f] (X.act [a] σ)) (X.act [a] (X.act [b] σ)) := by
  intro f X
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
  refine ⟨w,eq,by rw [eq.budget]; exact under,?_,?_,env_rebase A [a] b σ⟩
  · intro k hk
    rw [eq.row,← slot.low k (Fin.lt_def.mpr (by omega))]
    exact agree k (by omega)
  · have h := rename_rebase A [a] b x
    rw [guard.fix a key.crit.ge,guard.fix b saved.crit.ge,guard.fix a key.crit.ge] at h
    exact h.trans (guard.fix a key.crit.ge).symm

/-- At fixed width V a vector with V+3 coordinates has a guard at the end.
Older outer owners have V+1 coordinates and retain row zero as guard. -/
def guardAt (V : Nat) : Obj m → Option (Position m)
  | .raw (.cutoff p) => some p
  | .raw _ => none
  | @Value.marked _ n _ q _ _ => some (if n = V+2 then q (Fin.last n) else q 0)

theorem guardAt_outer : guardAt V (.marked q D σ) = some (q 0) := by simp [guardAt]
theorem guardAt_nested : guardAt V (nested p q D σ) = some p := by
  simp [nested,guardAt,vector_last]

theorem guardAt_rename (A : BinaryFamily) (fs : List Nat) (c : Obj m) :
    guardAt V (rename A fs c) = (guardAt V c).map (through A fs) := by
  cases c with
  | raw u => cases u <;> rfl
  | marked q D σ =>
    simp only [rename,guardAt,Option.map_some]
    split <;> rfl

variable {c y : Obj m} {z : Position m} {fs : List Nat}

theorem guardAt_live (live : Within z c) (hit : guardAt V c = some p) : p < z := by
  cases c with
  | raw u =>
    cases u with
    | numeral | slice => contradiction
    | cutoff i =>
      have eq : i = p := Option.some.inj hit
      exact eq ▸ live i rfl
  | marked q D σ =>
    simp only [guardAt,Option.some.injEq] at hit
    subst p
    split <;> exact live.1 _

def IsSmallAt (V : Nat) (x c : Obj m) : Prop :=
  MoveEntryDecoder.numeralLt x c ∨ ∃ p, guardAt V c = some p ∧ Within p x

theorem small_iff (hit : guardAt V c = some p) :
    IsSmallAt V x c ↔ Within p x := by
  refine ⟨?_,fun h => .inr ⟨p,hit,h⟩⟩
  rintro (⟨_,_,_,rfl,_⟩ | ⟨z,h,mark⟩)
  · contradiction
  · exact Option.some.inj (h.symm.trans hit) ▸ mark

theorem IsSmallAt.keep (h : IsSmallAt V x c) (ok : Within (s.coords 0) c)
    (rows : Rows A fs s t 0) : IsSmallAt V (rename A fs x) (rename A fs c) := by
  rcases h with num | ⟨p,hit,good⟩
  · exact .inl num.keep
  have safe : (through A fs p).val < m := by
    apply Nat.lt_of_le_of_lt (through_mono A fs (guardAt_live ok hit).le)
    rw [← rows 0 le_rfl]
    exact Nat.lt_of_le_of_lt ((t.rows 0).trans t.bounded) t.inside
  exact .inr ⟨through A fs p,by rw [guardAt_rename,hit]; rfl,good.keep fs safe⟩

private theorem up {i : Kind} {v : Value m i} (h : Within p v) (le : p ≤ z) :
    Within z v := by
  induction v with
  | number => trivial
  | raw => exact fun _ e => lt_of_lt_of_le (h _ e) le
  | graph => exact lt_of_lt_of_le h le
  | marked => exact ⟨fun j => lt_of_lt_of_le (h.1 j) le,h.2⟩
  | classOf _ _ ih => exact fun j => ih j (h j)

theorem IsSmallAt.trans (h : IsSmallAt V x y) (k : IsSmallAt V y c) : IsSmallAt V x c := by
  rcases k with ⟨j,l,rfl,rfl,jl⟩ | ⟨z,hit,mark⟩
  · rcases h with ⟨i,j',rfl,eq,ij⟩ | ⟨_,bad,_⟩
    · cases eq
      exact .inl ⟨_,_,rfl,rfl,ij.trans jl⟩
    · contradiction
  · apply (small_iff hit).mpr
    rcases h with ⟨_,_,rfl,_⟩ | ⟨p,hp,inside⟩
    · exact fun _ impossible => nomatch impossible
    · exact up inside (guardAt_live mark hp).le

end LaverWA0.MoveLiveNest
