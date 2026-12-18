import Q5Bounds.Compiler.Execution

/-!
# Global time for the bounded-witness test

We use remaining budget as a decreasing clock. At actual budget `b`, a
receipt for numeral `i` certifies `i+b<m`. Future calls may restore local
credit, but they always decrease the actual budget. The test key uses
empty captures and is disjoint from every class declaration key.

A plan extends the native compiler's abstract evidence interface with
the observations used by the tester. Native code continues to use
`Checked`. Each extra callable must have a genuine saved entry.
-/

namespace Q5Bounds.Q5.Lower.Clock

open LaverWA0 LaverWA0.MoveLive
open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open Q5Bounds.FiniteTable (BinaryFamily)
open MoveEntryOwner (Obj Tuple Value Within env rename)
open MovePullFunding (Base)
open MoveEntryReserve (Image)
open MoveEntryTwiceTrace (Entry)

variable {m V d : Nat} {A : BinaryFamily} {x : Obj m}

abbrev key (m : Nat) : Value m .cls := .classOf .falsum (empty m)
abbrev num (m i : Nat) : Obj m := .raw (.numeral i)

def Timely (d : Nat) (x : Obj m) : Prop := ∀ i, x = num m i → i+d < m

theorem Timely.move (h : Timely d x) (A : BinaryFamily) (fs : List Nat) :
    Timely d (rename A fs x) := by
  intro i eq
  apply h i
  cases x with
  | raw u => cases u <;> first | exact eq | cases eq
  | marked => contradiction

theorem key_move (A : BinaryFamily) (fs : List Nat) : rename A fs (key m) = key m := by
  apply congrArg (fun t : Tuple m [] => Value.classOf .falsum t)
  funext s j
  cases j

/-- Observations and introductions allowed only in the active frame.
In particular, the clock may not be read in an arbitrary dormant slot. -/
structure Test (E : Evidence m V) (s : Base m V) : Prop where
  tick : ∀ {x}, Timely s.budget.val x → E s (.bel x (key m)) .fact
  readTick : ∀ {x v}, E s (.bel x (key m)) v → Timely s.budget.val x
  lit : ∀ {i j}, i < j → E s (.mem (num m i) (num m j)) (.numeral i j)
  pair : ∀ {S T v}, E s (.pair S T) v → ∃ a b, E s S a ∧ E s T b
  witness : ∀ {B F : Ctx} {i : Kind} {p : Formula language (i::B) F} {β σ v},
    E s (.someValue i p β σ) v → ∃ (y : Value m i) (w : Cell), E s (read p (cons y β) σ) w

abbrev Only {m : Nat} (_ _ : Obj m) : Prop := False

inductive Plan (A : BinaryFamily) {m V : Nat} : Evidence m V → Base m V → Prop where
  | native {E : Evidence m V} {s : Base m V} {op xs} :
      Checked A Only E s op xs → Plan A E s
  | call {E : Evidence m V} {s : Base m V} {T v args} :
      E s T v → Supply E s T args → Plan A E s
  | reject {E : Evidence m V} {s : Base m V} {T v} :
      E s T v → Negative T → Plan A E s
  | ask {E : Evidence m V} {s : Base m V} :
      (∀ G : Evidence m V, Keeps A G → (∀ u T a, E u T a → G u T a) →
        Test G s → Plan A G s) → Plan A E s
  | save {E : Evidence m V} {s t u : Base m V} {S : Ty m} {caps : Caps m}
      {j : Fin (V+1)} :
      t.budget < s.budget → Callable S → j.val = S.rank → Entry t u j →
      (∀ z ∈ caps, E u z.1 z.2) →
      (∀ gs w, Image A gs u w → ∀ G : Evidence m V, Keeps A G →
        (∀ z ∈ caps, G w (z.1.map A gs) z.2) →
        ∀ args, Supply G w (S.map A gs) args → Plan A G w) →
      (∀ G : Evidence m V, Keeps A G → (∀ u T a, E u T a → G u T a) →
        ∀ v, G t S v → Plan A G t) → Plan A E s

end Q5Bounds.Q5.Lower.Clock
