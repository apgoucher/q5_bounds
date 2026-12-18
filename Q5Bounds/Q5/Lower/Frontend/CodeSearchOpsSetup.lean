import Q5Bounds.Q5.Lower.Frontend.CodeSearchOutputs
import Q5Bounds.Q5.Lower.Frontend.CodeSearchTypeGraph
import Q5Bounds.Q5.Lower.Frontend.CodeSearchZero
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitSetup
import Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueSeed

/-! # Operation comparisons in the common verifier context

The only new ground inputs are the check equality induction and the
five sentences already sufficient for the decoder's arithmetic. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force Decide
open Decide.Numericity (CheckRules)
open GraphKit (depth depth_ex depth_and depth_rename)
open SetArithmetic (rename three)
open DecoderArithmetic.Values (Data value rel renRel valueSize)
open Atoms.EqLogic (eqAt)
open private CodeInduction.Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p a b z x y u : Fin n} {σ τ : Fin 3 → Fin n}
  {f : Fin n → Fin m} {R : HF.Formula 3}
attribute [local irreducible] Force.tr Force.checkAt

open DecoderArithmetic.Values (extras)
variable {Ω : List (HF.Formula 1)}

abbrev base (Ω : List (HF.Formula 1)) := Same.augment (extras Ω)
abbrev theory (Ω : List (HF.Formula 1)) := setupTheory (withCollection (base Ω))
abbrev site (Ω : List (HF.Formula 1)) := atSite (theory Ω)

theorem background (h : Background Ω) : Background (base Ω) :=
  Same.insert (DecoderArithmetic.Values.provided h)

theorem data (Ω : List (HF.Formula 1)) : Data (theory Ω) :=
  DecoderArithmetic.Values.ofExtras (Ω:=Ω) fun _ h => collectionKept (.tail _ h)

theorem siteData (Ω : List (HF.Formula 1)) : Data (site Ω) :=
  (data Ω).map (f:=fun _ => Fin.last 11) fun _ h => .tail _ (List.mem_map_of_mem h)

theorem checks (Ω : List (HF.Formula 1)) : CheckRules (site Ω) progressSite :=
  setupChecks (collectionInputs (base Ω)) (setupFamily _)

theorem compareChecks (Ω : List (HF.Formula 1)) :
    Pf (site Ω) (Same.allChecks progressSite) (2^246+31) :=
  Same.run (checks Ω) (setupGround _)
    (.tail _ (Order.Compose.source (k:=11) (setupKept (collectionKept List.mem_cons_self))))

theorem succAt (Ω : List (HF.Formula 1)) :
    Agrees (site Ω) progressSite ArithmeticPath.canonical.succ :=
  successor (siteData Ω) (checks Ω) (setupNumbers (checks Ω)).closed (compareChecks Ω)

/-- Comparison of both verifier matrices reduces to forward transport
of sum and product and their two uniqueness laws. -/
theorem symbolsAt
    (plus : Above (site Ω) progressSite symbols.add)
    (times : Above (site Ω) progressSite symbols.mul)
    (one : Uniqueness (site Ω) progressSite) :
    SymbolTests (site Ω) progressSite :=
  ⟨Same.built (extras Ω), Zero.setup (collectionInputs (base Ω)), succAt Ω,
    add (siteData Ω) (checks Ω) (compareChecks Ω) plus one,
    mul (siteData Ω) (checks Ω) (compareChecks Ω) times one⟩

theorem equations
    (plus : Above (site Ω) progressSite symbols.add)
    (times : Above (site Ω) progressSite symbols.mul)
    (one : Uniqueness (site Ω) progressSite) :
    Equations (site Ω) progressSite := by
  intro B₀ j s x y
  exact NumberLaws.atSetup (Ω:=base Ω) (symbolsAt plus times one) s x y

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation
end
