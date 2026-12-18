import Q5Bounds.Compiler.Commands
import Q5Bounds.Q5.Lower.Numerical
import Q5Bounds.Q5.Lower.Reserve

/-! # Moving an arbitrary formula at the first crossing

Reserve a gap before row j. Keep the two actors private to this scope.
The graph token publishes only a radius and a residue. A call can use
this certificate after any common route of its captured environment. -/

namespace Q5Bounds.Q5.Lower

open FiniteTable LaverWA0 MoveLive
open ScopeSupportFibres (Position move)
open MoveGraphRadiusKey (Key key)
open MoveEntryOwner (Obj Value Within rename obj Tuple)
open MoveEntryPort (Rows)
open MoveReserve (through through_mono through_gap_iff square rebase)
open MovePullFunding (Base)

variable {A : BinaryFamily} {m V J G d : Nat} {s t : Base m V}
    {j : Fin (V+1)} {radius : Position m}

structure Relay (A : BinaryFamily) (s : Base m V) (j : Fin (V+1))
    (radius : Position m) (J G : Nat) : Prop where
  low : radius ≤ s.coords 0
  fixes : radius.val ≤ signature m G
  margin : ∃ b, b < s.coords j ∧ ∀ i, i < j →
    ScopeSupportFibres.move A m J (s.coords i) = ScopeSupportFibres.move A m G (s.coords i) ∧ ScopeSupportFibres.move A m G (s.coords i) < b

private theorem sig_route (A : BinaryFamily) (m : Nat) (fs : List Nat) (G : Nat) :
    signature m (rebase A m fs G) =
      (through A fs (⟨signature m G, Nat.lt_succ_of_le (signature_le m G)⟩ : Position m)).val := by
  induction fs with
  | nil => rfl
  | cons a fs ih =>
    change signature m ((A m).mul a (rebase A m fs G)) = act A m a _
    rw [signature_mul,ih]
    rfl

theorem Relay.keep {fs : List Nat} (h : Relay A s j radius J G)
    (rows : Rows A fs s t j.val) :
    Relay A t j (through A fs radius) (rebase A m fs J) (rebase A m fs G) := by
  obtain ⟨b,hb,ht⟩ := h.margin
  have lt : (through A fs (s.coords j)).val < m := by
    rw [← rows j le_rfl]
    exact Nat.lt_of_le_of_lt ((t.rows j).trans t.bounded) t.inside
  have gap : through A fs b < through A fs (s.coords j) :=
    (through_gap_iff A fs hb).2 (Nat.lt_of_le_of_lt (through_mono A fs hb.le) lt)
  refine ⟨?_, ?_, through A fs b, ?_, ?_⟩
  · rw [rows 0 (Nat.zero_le _)]
    exact through_mono A fs h.low
  · rw [sig_route]
    exact through_mono A fs h.fixes
  · rwa [rows j le_rfl]
  · intro i hi
    obtain ⟨eq,small⟩ := ht i hi
    rw [rows i (Nat.le_of_lt hi), square, square, eq]
    exact ⟨rfl, (through_gap_iff A fs small).2
      (Nat.lt_trans (through_mono A fs small.le |>.trans_lt gap) lt)⟩

/-- Enter a shorter-lived frame. The high rows descend one position
and all the low rows are simultaneously images along both routes. -/
theorem Relay.enter (h : Relay A s j radius J G) :
    ∃ t : Base m V, t.budget < s.budget ∧
      ∀ i, i < j → t.coords i = ScopeSupportFibres.move A m J (s.coords i) ∧
        t.coords i = ScopeSupportFibres.move A m G (s.coords i) := by
  obtain ⟨b, hb, common⟩ := h.margin
  let c (i : Fin (V+1)) : Nat :=
    if i < j then (ScopeSupportFibres.move A m G (s.coords i)).val else (s.coords i).val - 1
  have high (i : Fin (V+1)) (hi : j ≤ i) : b.val < (s.coords i).val :=
    hb.trans_le (s.ordered.monotone hi)
  have inc {i k : Fin (V+1)} (ik : i < k) : c i < c k := by
    unfold c
    by_cases kj : k < j
    · rw [if_pos (ik.trans kj), if_pos kj]
      exact (through_gap_iff A [G] (s.ordered ik)).2
        (Nat.lt_trans (common i (ik.trans kj)).2 (Nat.lt_trans hb
          (Nat.lt_of_le_of_lt ((s.rows j).trans s.bounded) s.inside)))
    rw [if_neg kj]
    have hk := high k (le_of_not_gt kj)
    split
    · next ij => have h1 := Fin.lt_def.mp (common i ij).2; omega
    · next ij => have hi := high i (le_of_not_gt ij)
                 have h1 := Fin.lt_def.mp (s.ordered ik)
                 omega
  have room : b.val < s.budget.val := hb.trans_le ((s.rows j).trans s.bounded)
  have below (i) : c i < s.budget.val := by
    unfold c
    split
    · next hi => exact Nat.lt_trans (common i hi).2 room
    · have h1 := Fin.le_def.mp ((s.rows i).trans s.bounded)
      omega
  let budget : Position m := ⟨s.budget.val - 1, Nat.lt_succ_of_le (Nat.le_trans
    (Nat.sub_le _ _) s.inside.le)⟩
  have drop : budget < s.budget := by simp only [Fin.lt_def, budget]; omega
  let t : Base m V := ⟨budget, budget,
    fun i => ⟨c i, Nat.lt_succ_of_le (Nat.le_trans (below i).le s.inside.le)⟩,
    fun i => Nat.le_sub_one_of_lt (below i), fun _ _ ik => inc ik, le_rfl, Nat.lt_trans drop s.inside⟩
  refine ⟨t,drop,?_⟩
  intro i hi
  have e : t.coords i = ScopeSupportFibres.move A m G (s.coords i) := by apply Fin.ext; exact if_pos hi
  exact ⟨e.trans (common i hi).1.symm,e⟩

/-- The argument may have arrived via an unrelated route. It suffices
that the actual token and the graph procedure have the same public key. -/
theorem Relay.align (h : Relay A s j radius J G) {x y : Obj m}
    (edge : Edge A (key radius J) x y) :
    rename A [J] x = rename A [G] y := by
  have room : radius.val < m := Nat.lt_of_le_of_lt
    (h.low.trans ((s.rows 0).trans s.bounded)) s.inside
  obtain ⟨image, low⟩ := edge.redeem room (a := J) rfl
  rw [← image]
  symm
  exact MoveEntryCollect.fixed (Z := obj A m) (z := y) (p := radius) low [G]
    (fun i hi => Fin.ext (fixes_below_signature A m G i.val (Nat.lt_of_lt_of_le hi h.fixes)))

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveLive.Source (space atForm)

variable {F : Ctx} {σ τ : Tuple m F}

/-- Exactly the free parameters of the transport rule. Bound variables,
including classes, require no external argument. -/
structure Follows (k : Key m) (σ τ : Tuple m F) : Prop where
  edge : ∀ i : Variable F .raw, Edge tables k (σ i) (τ i)
  same : ∀ i : Variable F .num, σ i = τ i
  closed : ∀ _ : Variable F .cls, False

theorem Relay.matchTuple (h : Relay tables s j radius J G) (args : Follows (key radius J) σ τ) :
    Eq (α := Tuple m F) ((space m F).act [J] σ) ((space m F).act [G] τ) := by
  funext k i
  change rename tables [J] (σ i) = rename tables [G] (τ i)
  cases k with
  | raw => exact h.align (args.edge i)
  | cls => exact (args.closed i).elim
  | num => rw [args.same]; cases τ i; rfl

variable {Q : Obj m → Obj m → Prop} {E : Evidence m V} {v k : Cell} {vs : List Cell}

private theorem transfer (p : Form F) (wide : formulaRank p + 1 < j.val)
    (stable : Keeps tables E) {f g : Nat} (drop : t.budget < s.budget)
    (rows : ∀ i, i < j → t.coords i = ScopeSupportFibres.move tables m f (s.coords i) ∧
                          t.coords i = ScopeSupportFibres.move tables m g (s.coords i))
    (same : Eq (α := Tuple m F) ((space m F).act [f] σ) ((space m F).act [g] τ))
    (value : E s ((atForm m p).run σ) v) (kont : E s (.kont ((atForm m p).run τ)) k) :
    Checked tables Q E s (.declare (.call 0 [1])) (k :: v :: vs) := by
  have arg := stable.move (t := t) (fs := [f]) value (by
    rw [(atForm m p).height σ]
    exact fun i hi => (rows i (by change i.val ≤ formulaRank p at hi; omega)).1)
  have out := stable.move (t := t) (fs := [g]) kont (by
    rw [Ty.rank,(atForm m p).height τ]
    exact fun i hi => (rows i (Nat.lt_of_le_of_lt hi wide)).2)
  have eq := ((atForm m p).act [f] σ).trans
    ((congrArg (atForm m p).run same).trans ((atForm m p).act [g] τ).symm)
  rw [eq] at arg
  exact Checked.advance drop (Checked.call rfl rfl out (.ret arg))

theorem Relay.forward (h : Relay tables s j radius J G) (p : Form F)
    (wide : formulaRank p + 1 < j.val) (args : Follows (key radius J) σ τ)
    (stable : Keeps tables E) (value : E s ((atForm m p).run σ) v)
    (kont : E s (.kont ((atForm m p).run τ)) k) :
    Checked tables Q E s (.declare (.call 0 [1])) (k :: v :: vs) := by
  obtain ⟨_,drop,rows⟩ := h.enter
  exact transfer p wide stable drop rows (h.matchTuple args) value kont

/-- Reverse transport acts on the entire formula, without choosing any
preimage of a witness bound by an existential in p. -/
theorem Relay.backward (h : Relay tables s j radius J G) (p : Form F)
    (wide : formulaRank p + 1 < j.val) (args : Follows (key radius J) σ τ)
    (stable : Keeps tables E) (value : E s ((atForm m p).run τ) v)
    (kont : E s (.kont ((atForm m p).run σ)) k) :
    Checked tables Q E s (.declare (.call 0 [1])) (k :: v :: vs) := by
  obtain ⟨_,drop,rows⟩ := h.enter
  exact transfer p wide stable drop (fun i hi => (rows i hi).symm)
    (h.matchTuple args).symm value kont

end Q5Bounds.Q5.Lower
