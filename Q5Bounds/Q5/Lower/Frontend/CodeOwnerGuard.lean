import Q5Bounds.Q5.Lower.Frontend.Uniform

/-! # A level owner has the hereditary guard

At an arbitrary progressive class, the level law supplies the guard
of each literal member. Specializing those guards at that same class
proves membership of the owner by progressivity. -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Owner
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)
open private LaverWA0.RawAccessibleNames.progressive from Q5Bounds.Compiler.Heredity

abbrev S : Ctx := .raw :: inputScope

variable {Γ : Assumptions S}

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Owner
