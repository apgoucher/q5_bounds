import Q5Bounds.Q5.Lower.GraphPull

/-! # Supplying the reflection procedure from the prepared frame

A private slot for each image is convenient for the two cuts. Only the
original parameter slots occur in the exported implication. The images
are chosen after the current arguments are supplied.
-/
namespace Q5Bounds.Q5.Lower

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple Value Within Obj env)
open MovePullFunding (Base)
open MoveLive MoveLive.Source
open MoveGraphRadiusKey (key)
open ScopeSupportFibres (Position)

namespace GraphEntry

variable {m V : Nat} {s : Base m V} {i : Kind} {U : Ctx}

def slots : Ctx → Ctx
  | [] => []
  | i::U => i::i::slots U

def atSlot (b : Bool) : {U : Ctx} → {i : Kind} → Variable U i → Variable (slots U) i
  | _::_, _, .here => if b then .there .here else .here
  | _::_, _, .there j => .there (.there (atSlot b j))

def pair : {U : Ctx} → Tuple m U → Tuple m U → Tuple m (slots U)
  | [], _, _ => empty m
  | _::_, x, y => cons (x .here) (cons (y .here)
        (pair (fun j => x (.there j)) (fun j => y (.there j))))

theorem select (x y : Tuple m U) (i : Kind) (j : Variable U i) (b : Bool) :
    pair x y (atSlot b j) = if b then y j else x j := by
  induction j with
  | here => cases b <;> rfl
  | there j ih =>
    exact ih (fun k => x (.there k)) (fun k => y (.there k))

theorem pairLive (x y : Tuple m U) (lx : (space m U).live x s) (ly : (space m U).live y s) :
    (space m (slots U)).live (pair x y) s := by
  induction U with
  | nil => exact fun {_} i => nomatch i
  | cons i U ih =>
    exact extendLive (extendLive
      (ih (fun k => x (.there k)) (fun k => y (.there k))
        (fun k => lx (.there k)) (fun k => ly (.there k))) (ly .here)) (lx .here)

abbrev params (U : Ctx) := Kind.raw :: Kind.raw :: slots U

def pick (b : Bool) : Actual U (params U) :=
  fun j => .fvar (.there (.there (atSlot b j)))

def old : Raw (params U) := .fvar .here

def outerCut : Raw (params U) := .fvar (.there .here)

def bare (r : Position m) : Obj m := .raw (.cutoff r)

def fill (r D : Position m) (x y : Tuple m U) : Tuple m (params U) :=
  cons (bare r) (cons (bare D) (pair x y))

theorem left (r D : Position m) (x y : Tuple m U) :
    Eq (α := Tuple m U) (arguments (pick false) (fill r D x y)) x := by
  funext i j
  exact select x y i j false

theorem right (r D : Position m) (x y : Tuple m U) :
    Eq (α := Tuple m U) (arguments (pick true) (fill r D x y)) y := by
  funext i j
  exact select x y i j true

def law (P : Form (.raw::U)) : Form (params U) :=
  graphLaw old P (pick false)

variable {j : Fin (V+1)} {rank child : Nat}
  {p w q r D : Position m} {J G J₀ : Nat}

open private LaverWA0.MoveLive.valueHigher from Q5Bounds.Compiler.Operands

private theorem readyTuple (x : Tuple m U) (d : Position m) (lt : d < s.coords 0)
    (fit : ∀ i : Variable U .raw, Within d (x i))
    (closed : ∀ _ : Variable U .cls, False) :
    (space m U).live x s := by
  intro i k
  cases i with
  | raw => exact LaverWA0.MoveLive.valueHigher (fit k) lt.le
  | num => exact (show ∀ a : Value m .num, Live s a by intro a; cases a; trivial) (x k)
  | cls => exact (closed k).elim

theorem windowLive (win : Installed tables s j p w q r D J G J₀)
    (x y : Tuple m U) (fit : ∀ i : Variable U .raw, Within r (x i))
    (follows : Follows (key D J) x y) :
    (space m (params U)).live (fill r D x y) s := by
  have lt := (win.window.next.trans win.window.inside).trans win.live
  have cap := Nat.lt_of_le_of_lt (win.live.le.trans ((s.rows 0).trans s.bounded)) s.inside
  have low : (space m U).live x s := readyTuple x r lt fit follows.closed
  have high : (space m U).live y s := readyTuple y D win.live (fun k => follows.below cap k) follows.closed
  have guard (z : Position m) (h : z < s.coords 0) : Live s (bare z) := by
    intro i hi
    have eq : z = i := Option.some.inj hi
    exact eq ▸ h
  intro t j
  exact extendLive (y := bare r) (extendLive (y := bare D) (pairLive x y low high) (guard D win.live)) (guard r lt) j

end GraphEntry
end Q5Bounds.Q5.Lower
