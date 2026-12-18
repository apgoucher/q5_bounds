import Q5Bounds.Q5.Lower.ReserveDecoder

/-!
# A restriction method prepared at the birth of an outer cutoff

The saved method needs no class argument at its allocation site.
It carries an interior grid and three actors for the eventual nested
declaration. All three are rebased along the route into the saved body.
-/

namespace Q5Bounds.Q5.Lower

open FiniteTable LaverWA0
open ScopeSupportFibres (Position move)
open MovePullFunding (Base)
open MoveEntryPort (Rows)
open MoveEntryReserve (Image image)
open MoveLive (high)
open MoveLiveNest (Handle Strong)
open MoveReserve (through rebase square through_mono through_gap_iff)
open MoveDecodedReserve (signatureAfter)

variable {A : BinaryFamily} {m V r d : Nat} {p : Position m}
  {s t w : Base m V} {fs : List Nat}

/-- The first and last actions of the route fix the input and
the output captures respectively. Only the middle one is the decoder. -/
structure NestedRoute (A : BinaryFamily) (d r : Nat) (p : Position m)
    (s t : Base m V) (a b c : Nat) : Prop where
  reserve : Reserve A d t
  drop : t.budget < s.budget
  rows : Rows A [b,a,c] s t V
  key : Handle A p s.coords r t a
  gap : p < s.coords 0
  above : s.head < move A m a p
  first : (s.coords (high V)).val ≤ signature m c
  last : (t.coords (high V)).val ≤ signature m b

def NestPlan (A : BinaryFamily) (d r : Nat) (p : Position m) (s : Base m V) :=
  ∃ t a b c, NestedRoute A d r p s t a b c

private theorem raiseSig {x : Position m} {a : Nat} (le : x.val ≤ signature m a)
    (A : BinaryFamily) (fs : List Nat) :
    (through A fs x).val ≤ signature m (rebase A m fs a) := by
  let y : Position m := ⟨signature m a, Nat.lt_succ_of_le (signature_le ..)⟩
  rw [signatureAfter fs a y rfl]
  exact through_mono A fs (show x ≤ y from le)

/-- The entire construction survives an arbitrary admissible route
of the saved slot. No preimage of any later class is required. -/
theorem NestPlan.keep (plan : NestPlan A d r p s) (im : Image A fs s w) :
    NestPlan A d r (through A fs p) w := by
  obtain ⟨t,a,b,c,h⟩ := plan
  have under : (through A fs s.budget).val < m := im.budget ▸ w.inside
  have less {x y} (xy : x < y) (ys : y ≤ s.budget) : through A fs x < through A fs y :=
    (through_gap_iff A fs xy).mpr (Nat.lt_of_le_of_lt (through_mono A fs (xy.le.trans ys)) under)
  obtain ⟨u,hit⟩ := image (A := A) t fs
    (Nat.lt_of_le_of_lt (through_mono A fs h.drop.le) under)
  refine ⟨u,rebase A m fs a,rebase A m fs b,rebase A m fs c,
    h.reserve.keep hit,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hit.budget,im.budget]
    exact less h.drop le_rfl
  · intro i hi
    rw [hit.row,h.rows i hi,im.row]
    change through A fs (move A m b (move A m a (move A m c (s.coords i)))) =
      move A m _ (move A m _ (move A m _ (through A fs (s.coords i))))
    rw [square,square,square]
  · have hk := h.key.keep (t := u) (fs := fs) (fun i _ => hit.row i)
    have eq : w.coords = MoveEntryDecoder.moved A fs s.coords := funext im.row
    rwa [eq]
  · rw [im.row]
    exact less h.gap ((s.rows 0).trans s.bounded)
  · rw [im.head,square]
    apply (through_gap_iff A fs h.above).mpr
    exact Nat.lt_of_le_of_lt (through_mono A fs s.bounded) under
  · rw [im.row]
    exact raiseSig h.first A fs
  · rw [hit.row]
    exact raiseSig h.last A fs

theorem NestedRoute.agree {a b c : Nat} (h : NestedRoute A d r p s t a b c)
    {X : MoveEntryPort.Space A m} {x : X.carrier} (caps : X.live x (s.coords (high V))) :
    X.act [b,a,c] x = X.act [a] x := by
  have live : X.live (X.act [a] x) (t.coords (high V)) := by
    have row := h.key.row (high V) (by change min 1 V ≤ r+1; omega)
    rw [row]
    refine X.keep caps [a] ?_
    change (move A m a (s.coords (high V))).val < m
    rw [← row]
    exact Nat.lt_of_le_of_lt ((t.rows _).trans t.bounded) t.inside
  rw [show [b,a,c] = [b] ++ ([a] ++ [c]) from rfl,X.append,X.append,X.fix caps c h.first]
  exact X.fix live b h.last

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple Within env rename Obj)
open MoveLiveNest (guardAt IsSmallAt small_iff nested guardAt_nested nested_live)

/-- Apply the prepared method to the *current* subject and descriptor.
The returned name lies under the transported cutoff, and the subject
is small for that very name. -/
theorem NestPlan.invoke {F : Ctx} {x owner : Obj m}
    (plan : NestPlan A d r p s) (D : Desc F) (σ : Tuple m F)
    (hit : guardAt V owner = some p) (mark : IsSmallAt V x owner)
    (caps : ∀ {i} (j : Variable F i), Within (s.coords (high V)) (σ j)) :
    ∃ t a fs, Reserve A d t ∧ t.budget < s.budget ∧ Rows A fs s t V ∧
      Handle A p s.coords r t a ∧
      IsSmallAt V (rename A fs x) (nested p s.coords D σ) ∧
      IsSmallAt V (nested p s.coords D σ) (rename A fs owner) ∧
      Within (t.coords 0) (nested p s.coords D σ) ∧
      Eq (α := Tuple m F) ((env A m F).act fs σ) ((env A m F).act [a] σ) := by
  obtain ⟨t,a,b,c,h⟩ := plan
  have below : move A m a p < t.coords 0 := by
    rw [h.key.row 0 (Nat.zero_le _)]
    exact act_strict_below_cap A m a _ _ h.gap (by
      change (move A m a (s.coords 0)).val < m
      rw [← h.key.row 0 (Nat.zero_le _)]
      exact Nat.lt_of_le_of_lt ((t.rows 0).trans t.bounded) t.inside)
  have before : p.val ≤ signature m c :=
    Nat.le_trans (h.gap.le.trans (s.ordered.monotone (Fin.zero_le _))) h.first
  have after : p.val ≤ signature m b := by
    exact Nat.le_trans (Nat.le_trans (h.gap.le.trans (s.rows 0)) (h.above.trans below).le)
      (Nat.le_trans (t.ordered.monotone (Fin.zero_le (high V))) h.last)
  have exactHit : through A [b,a,c] p = move A m a p := by
    change move A m b (move A m a (move A m c p)) = _
    have hc : move A m c p = p := Fin.ext (fixes_below_signature A m c _ (Nat.lt_of_lt_of_le
      (h.gap.trans_le (s.ordered.monotone (Fin.zero_le (high V)))) h.first))
    rw [hc]
    exact Fin.ext (fixes_below_signature A m b _ (Nat.lt_of_lt_of_le
      (below.trans_le (t.ordered.monotone (Fin.zero_le (high V)))) h.last))
  have fit i : s.coords i < move A m a p := (s.rows i).trans_lt h.above
  have low := h.gap.trans (fit 0)
  refine ⟨t,a,[b,a,c],h.reserve,h.drop,h.rows,h.key,?_,?_,?_,?_⟩
  · have old := (small_iff hit).mp mark
    rw [show [b,a,c] = [b] ++ ([a] ++ [c]) from rfl,MoveEntryOwner.rename_append,
      MoveEntryOwner.rename_append,old.fix c before,old.fix a h.key.crit.ge,old.fix b after]
    exact (small_iff guardAt_nested).mpr old
  · refine .inr ⟨_,?_,nested_live low fit caps⟩
    rw [MoveLiveNest.guardAt_rename,hit,Option.map_some,exactHit]
  · exact nested_live (low.trans below) (fun i => (fit i).trans below) caps
  · exact h.agree (X := env A m F) (x := σ) caps

end Q5Bounds.Q5.Lower
