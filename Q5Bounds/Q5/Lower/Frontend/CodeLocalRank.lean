import Q5Bounds.Q5.Lower.Frontend.CodeLocalPull
import Q5Bounds.Q5.Lower.Frontend.CodeLocalLevel

/-! # A reflected name of the ordinal height has an outgoing edge -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

variable {r h : Nat} {x y w z : Raw inputScope}

abbrev imageExists : Pred inputScope :=
  (edge ((key.weakenFree Kind.raw).weakenFree Kind.raw) (old top) top).existsFreeTop Kind.raw

theorem totality : Deduction context ((low.imp imageExists).forallFreeTop Kind.raw) 5961 111 :=
  initialFacts.left.right.left.enlarge (by decide) le_rfl
end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
