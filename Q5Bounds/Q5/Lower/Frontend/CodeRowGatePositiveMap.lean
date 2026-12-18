import Q5Bounds.Q5.Lower.Frontend.CodeRowPropBinary

/-! # Substitution through a binary connective of the verifier -/
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open Propositional (combine)
open private Line.rename_and Line.rename_or from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem combineMap {n m : Nat} (f : Fin n → Fin m) (k : Nat) (p q : HF.Formula n) :
    rename f (combine k p q) = combine k (rename f p) (rename f q) := by
  unfold combine
  split
  · rw [Line.rename_and]
  · rw [Line.rename_or]
  · rfl
  · rw [Line.rename_and]; rfl
  · rfl
end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
