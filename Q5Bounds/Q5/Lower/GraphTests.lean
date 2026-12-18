import Q5Bounds.Q5.Lower.GraphReflection
import Q5Bounds.Q5.Lower.GraphSetup

/-! # Public graph tests, universally closed in all their parameters -/
namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive MoveLive.Source
open MoveEntryOwner (Tuple Obj Value Within rename)
open MovePullFunding (Base)
open MoveLiveNest (IsSmallAt guardAt small_iff)
open MoveGraphRadiusKey (key)
open ScopeSupportFibres (Position)
open GraphEntry (bare)
variable {F U : Ctx} {i : Kind} {m V d e rank : Nat} {j : Fin (V+1)}

open GraphSetup (names)
open GraphEntry (slots atSlot)

def quantify (F : Ctx) : (U : Ctx) → Form (U ++ F) → Form F
  | [], P => P
  | i::U, P => quantify F U (P.forallFreeTop i)

def before {U : Ctx} (F : Ctx) : {i : Kind} → Variable U i → Variable (U ++ F) i
  | _, .here => .here
  | _, .there j => .there (before F j)

def after {F : Ctx} (U : Ctx) : VariableRenaming F (U ++ F) :=
  match U with
  | [] => fun j => j
  | _::U => fun j => .there (after U j)

def label (U : Ctx) : Cls (U ++ names) := .fvar (after U .here)
def cutAt (U : Ctx) : Raw (U ++ names) := .fvar (after U (.there (.there .here)))

def source (U : Ctx) : Actual U (slots U ++ names) :=
  fun j => .fvar (before names (atSlot false j))

def target (U : Ctx) : Actual U (slots U ++ names) := fun {i} j =>
  .fvar (before names (atSlot (match i with | .raw => true | _ => false) j))

def single (U : Ctx) : Actual U (U ++ names) := fun j => .fvar (before names j)

/-- The antecedents in this test are graph edges for the free raw
variables. Numerical parameters use the same slot on both sides. -/
def moveTest (P : Form U) : Form names :=
  quantify names (slots U) (transfer P (label (slots U)) (source U) (target U))

def reflectTest (P : Form (.raw::U)) : Form names :=
  quantify names U (reflect P (cutAt U) (single U))

end Q5Bounds.Q5.Lower.GraphKit
