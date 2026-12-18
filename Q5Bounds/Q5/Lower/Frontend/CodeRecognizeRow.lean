import Q5Bounds.Q5.Lower.Frontend.CodeRecognizeCases

/-! # Deriving the rule classification from arithmetic and child data -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Recognize
open Quantified (ax ap push room)
open Children (D cap answer lift up bindSlots)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

abbrev budget := H-4096

/-- These inputs are separate from the initial-line and propagation rules.
The three unary tags use the change-of-assignment route. -/
structure Inputs (Ξ : List (HF.Formula 5)) : Prop where
  unpack : D (opened Ξ) packet budget
  order : D (whereAt Ξ) (comparison 17) budget
  self : D (whereAt Ξ) (Quantified.reflexive 17) budget
  reject : D (whereAt Ξ) overflow budget
  mp : D (.eq 5 3 :: whereAt Ξ) (twoChildren site 10 9 7) budget
  generalize : D (.eq 5 2 :: whereAt Ξ) (oneChild site 10 9 8 7) budget
  weaken : D (.eq 5 1 :: whereAt Ξ) (oneChild site 10 9 8 7) budget
  substitute : D (.eq 5 0 :: whereAt Ξ) (oneChild site 10 9 8 7) budget

variable {Ξ : List (HF.Formula 5)}

private theorem added (Ξ : List (HF.Formula 5)) (q : HF.Formula 17) :
    Anchor (q :: whereAt Ξ) site 9 8 7 budget := by
  have x := (anchor Ξ).grow (show 96 ≤ budget by decide)
  exact ⟨Quantified.push q x.table,Quantified.push q x.key,Quantified.push q x.assigned⟩

end Row.Recognize

namespace Row
open Children (D)

end Row
end Q5Bounds.Frontend.SetProof
end
