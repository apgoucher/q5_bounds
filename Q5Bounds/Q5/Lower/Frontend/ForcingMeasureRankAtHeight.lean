import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureChosen
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureOrdinals

/-! # Discharge the two ordinal bounds before the trace tests -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open Force (Pf T Site tr Bundle checkAt)
open Search.Reflection.Operation
open Search.Reflection.Operation.Forward.Joint
open Prepared.Bearing
open Pinned (targetSite)
open SetArithmetic (rename two)
open Superhuge (subset both)
open Two (domain)
open CodeInduction
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Superhuge (uncountableCardinal)
open Order.Compose (level levelLaw)
open Order.Compose.Joint.Ordinals (precise)
open GraphKit.Orders (inLevelF)

variable {n h : Nat} {Γ : List (HF.Formula n)} {w : Site n}
    {p U l : Fin n} {ρ : Fin 7 → Fin n} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}

open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
attribute [local irreducible] Force.tr Force.checkAt

def afterHeight : List (HF.Formula 7) :=
  normalTests ++ [test 1 3 4 5 6, uncountableCardinal 2,
    down 0, first 1 2, next 1 2, hit 5 6 4, reflects 4 5 6, enumerates 5 6 2,
    slice .meet 4 5 6 2, slice .complement 4 5 6 2, slice .cone 4 5 6 2]

theorem afterHeightCount : afterHeight.length = 13 := by rfl

private theorem separate (q : HF.Formula 7) (z : q ∈ remaining) :
    q = cut 0 1 ∨ q = low 0 1 ∨ q = uncountableCardinal 1 ∨ q ∈ afterHeight := by
  simp only [remaining,afterHeight,cutInputs,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false] at z ⊢
  tauto

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick
end
