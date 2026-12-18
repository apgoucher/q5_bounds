import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicStable
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignBase

/-! # Reading an internal substitution row at both assignments

The row uses the recursion formula from TermRelation. The selected
truth values are the very same satisfaction formulas as in the
decoder book.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit get extra carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Recognize (site)
open Propositional (law)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U D x y t z a b c σ : Fin n}
    {ps : List (HF.Formula 5)} {f : Fin 17 → Fin n} {g : Fin n → Fin m}

open Unary.Alignment (row rowUse rowSize answer)
variable {T h τ i : Fin n}

private theorem stepMap (g : Fin n → Fin m) (U D x σ τ : Fin n) (k : Nat) :
    rename g (step k (sat U D x σ) (sat U D x τ)) =
      step k (sat (g U) (g D) (g x) (g σ)) (sat (g U) (g D) (g x) (g τ)) := by
  unfold step
  split <;> rw [rename,MP.satMap,MP.satMap]

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
