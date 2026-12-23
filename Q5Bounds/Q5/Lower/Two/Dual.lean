-- Adapted from hzy’s two-superhuge/lean/Two/Dual.lean in hzyhhzy/laver-table-results.
import Q5Bounds.Q5.Lower.Relay

/-!
Two distinct comparisons are needed at the larger critical window.
The public graph is still J. To compare both ends of one of its edges
we use G*J and G, while reflection uses G and G*G.
-/
namespace Q5Bounds.Q5.Lower
open FiniteTable LaverWA0 MoveLive
open ScopeSupportFibres (Position move)
open MoveGraphRadiusKey (Key key)
open MoveEntryOwner (Obj Value Within rename obj Tuple)
open MoveEntryPort (Rows)
open MoveReserve (through through_mono through_gap_iff square rebase)
open MovePullFunding (Base)
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveLive.Source (space atForm)

variable {A : BinaryFamily} {m V J G : Nat} {s t : Base m V}
    {j : Fin (V+1)} {r D D' : Position m}

private theorem unmove {p x : Position m}
    (small : move A m J x < move A m J p) : x < p :=
  lt_of_not_ge fun h => (not_lt_of_ge (through_mono A [J] h)) small

/-- Support can be read back through a single renaming even at a capped
boundary. The captured parameters in a marked object descend separately. -/
theorem unrename {i : Kind} {x : Value m i}
    (bound : Within (move A m J r) (rename A [J] x)) : Within r x := by
  induction x generalizing r with
  | number => trivial
  | graph k => exact unmove (A:=A) (J:=J) bound
  | raw u =>
    intro q hq
    apply unmove (A:=A) (J:=J)
    apply bound
    change ScopeSupportFibres.support (ScopeSupportFibres.rename (through A [J]) u) = _
    rw [ScopeSupportFibres.support_rename]
    exact Option.map_eq_some_iff.mpr ⟨q,hq,rfl⟩
  | marked q d σ ih =>
    exact ⟨fun a => unmove (A:=A) (J:=J) (bound.1 a), fun k => ih k (bound.2 k)⟩
  | classOf d σ ih => exact fun k => ih k (bound k)

theorem rebase_product (A : BinaryFamily) (m : Nat) (fs : List Nat) (a b : Nat) :
    rebase A m fs ((A m).mul a b) = (A m).mul (rebase A m fs a) (rebase A m fs b) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change (A m).mul f (rebase A m fs _) = _
    rw [ih,(A m).mul_distrib]
    rfl

structure Dual (A : BinaryFamily) (s : Base m V) (j : Fin (V+1))
    (r D : Position m) (J G : Nat) : Prop where
  compare : Relay A s j r ((A m).mul G J) G
  back : Relay A s j D G ((A m).mul G G)
  cover : D ≤ move A m J r
  jump : D ≤ move A m G r

theorem Dual.keep {fs : List Nat} (h : Dual A s j r D J G)
    (rows : Rows A fs s t j.val) :
    Dual A t j (through A fs r) (through A fs D) (rebase A m fs J) (rebase A m fs G) := by
  have a := h.compare.keep rows
  have b := h.back.keep rows
  rw [rebase_product] at a b
  refine ⟨a,b,?_,?_⟩
  · rw [square]
    exact through_mono A fs h.cover
  · rw [square]
    exact through_mono A fs h.jump

theorem Dual.shorten (h : Dual A s j r D J G) (le : D' ≤ D) :
    Dual A s j r D' J G :=
  ⟨h.compare,⟨le.trans h.back.low,Nat.le_trans le h.back.fixes,h.back.margin⟩,
   le.trans h.cover,le.trans h.jump⟩

open private LaverWA0.MoveLive.valueHigher from Q5Bounds.Compiler.Operands
open private Q5Bounds.Q5.Lower.transfer from Q5Bounds.Q5.Lower.Relay

/-- A visible output below D forces its input below r. -/
theorem Dual.align (h : Dual A s j r D J G) {x y : Obj m}
    (edge : Edge A (key D J) x y) :
    rename A [(A m).mul G J] x = rename A [G] y := by
  have room : D.val < m := Nat.lt_of_le_of_lt
    (h.back.low.trans ((s.rows 0).trans s.bounded)) s.inside
  obtain ⟨image,low⟩ := edge.redeem room (a:=J) rfl
  rw [image] at low ⊢
  have src : Within r x := unrename (J:=J) (A:=A) (LaverWA0.MoveLive.valueHigher low h.cover)
  have eq := MoveLiveNest.rename_rebase A [G] J x
  rw [src.fix G h.compare.fixes] at eq
  exact eq

variable {F : Ctx} {σ τ : Tuple m F}

theorem Dual.matchTuple (h : Dual tables s j r D J G) (args : Follows (key D J) σ τ) :
    Eq (α := Tuple m F) ((space m F).act [(tables m).mul G J] σ) ((space m F).act [G] τ) := by
  funext k i
  change rename tables [(tables m).mul G J] (σ i) = rename tables [G] (τ i)
  cases k with
  | raw => exact h.align (args.edge i)
  | cls => exact (args.closed i).elim
  | num => rw [args.same]; cases τ i; rfl

variable {Q : Obj m → Obj m → Prop} {E : Evidence m V} {v k : Cell} {vs : List Cell}

theorem Dual.forward (h : Dual tables s j r D J G) (p : Form F)
    (wide : formulaRank p + 1 < j.val) (args : Follows (key D J) σ τ)
    (stable : Keeps tables E) (value : E s ((atForm m p).run σ) v)
    (kont : E s (.kont ((atForm m p).run τ)) k) :
    Checked tables Q E s (.declare (.call 0 [1])) (k :: v :: vs) := by
  obtain ⟨_,drop,rows⟩ := h.compare.enter
  exact Q5Bounds.Q5.Lower.transfer p wide stable drop rows (h.matchTuple args) value kont

/-- Reverse transport acts on the entire formula. No preimage of an existential witness is needed. -/
theorem Dual.backward (h : Dual tables s j r D J G) (p : Form F)
    (wide : formulaRank p + 1 < j.val) (args : Follows (key D J) σ τ)
    (stable : Keeps tables E) (value : E s ((atForm m p).run τ) v)
    (kont : E s (.kont ((atForm m p).run σ)) k) :
    Checked tables Q E s (.declare (.call 0 [1])) (k :: v :: vs) := by
  obtain ⟨_,drop,rows⟩ := h.compare.enter
  exact Q5Bounds.Q5.Lower.transfer p wide stable drop (fun i hi => (rows i hi).symm)
    (h.matchTuple args).symm value kont

end Q5Bounds.Q5.Lower
