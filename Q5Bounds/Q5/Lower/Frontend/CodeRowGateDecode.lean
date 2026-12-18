import Q5Bounds.Q5.Lower.Frontend.CodeRowGateChildren
import Q5Bounds.Q5.Lower.Frontend.CodeRowGatePositive
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateRejectLabel
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateSelect

/-! # Inverting satisfaction at a binary formula

Each binary alternative opens its own two witnesses. For the matching
tag the two child equalities transport the combined formula. Every
other alternative contradicts the tag at this same formula address.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename)
open Strong (pad)
open MP (sat satMap Move)
open HistoryAgreement.Graph (formulaView)
open Propositional (combine)
open private binaryCase node from Q5Bounds.Q5.Lower.Frontend.CodeRowGatePositive
variable {n op k : Nat} {Γ : List (HF.Formula n)} {U D a x y : Fin n}

private theorem binaryMove (v : Key Γ U D a x y op) (σ : Fin n)
    (hk : k ∈ [5,6,7,8]) :
    Move Γ (binaryCase k U D a σ) (combine op (sat U D x σ) (sat U D y σ))
      (2^225+5000+54+54) := by
  unfold binaryCase
  apply Move.eliminate
  apply Move.eliminate
  simp only [combineMap,satMap]
  by_cases eq : k = op
  · subst k
    exact matched v.fresh.fresh (j:=1) (k:=0) (s:=σ.succ.succ)
  · intro i j
    exact pad (pairCase v.fresh.fresh hk eq (x:=1) (y:=0)
      (z:=combine k (sat U.succ.succ D.succ.succ 1 σ.succ.succ)
        (sat U.succ.succ D.succ.succ 0 σ.succ.succ)) i j) (by decide)

theorem decode (v : Key Γ U D a x y op) (σ : Fin n) :
    Move Γ (formulaView U D a σ) (combine op (sat U D x σ) (sat U D y σ))
      (2^226) := by
  unfold formulaView
  exact selectMoves (atomCase v)
    (Move.eliminate (oneCase v.fresh (k:=4) (by decide)))
    (binaryMove v σ (k:=5) (by decide))
    (binaryMove v σ (k:=6) (by decide))
    (binaryMove v σ (k:=7) (by decide))
    (binaryMove v σ (k:=8) (by decide))
    (Move.eliminate (oneCase v.fresh (k:=9) (by decide)))
    (Move.eliminate (oneCase v.fresh (k:=10) (by decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
