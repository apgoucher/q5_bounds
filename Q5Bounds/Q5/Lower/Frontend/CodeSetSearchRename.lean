import Q5Bounds.Q5.Lower.Frontend.CodeSetSearchSlots
import Q5Bounds.Q5.Lower.Frontend.CodeSetSearchMap

/-! # The two fresh numbers and the original input slot -/
namespace Q5Bounds.Frontend.SetProof.Search
open Q5Bounds.Q5.Lower
open LaverWA0
open GraphKit (depth_rename)
open SetArithmetic (rename three)
open private CodeInduction.Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n r k d : Nat} {Δ : List (HF.Formula 12)}

private def underTwo (σ : Fin n → Fin r) : Fin (n+2) → Fin (r+2) :=
  Fin.cases 0 (Fin.succ ∘ Fin.cases 0 (Fin.succ ∘ σ))

private theorem moveBoth (σ : Fin n → Fin r) (p : HF.Formula (n+2)) :
    rename σ (bothNat p) = bothNat (rename (underTwo σ) p) := rfl

private theorem movePoint (σ : Fin n → Fin r) (p q : HF.Formula (n+2)) :
    rename σ (pointwise p q) =
      pointwise (rename (underTwo σ) p) (rename (underTwo σ) q) := rfl

private theorem rightEq (u : HF.Formula 3) :
    rename orderSlots (bothNat (rename (three 0 1 5) u)) = last (bothNat u) := by
  rw [moveBoth,CodeInduction.Line.rename_comp,last,moveBoth]
  apply congrArg bothNat
  apply congrArg (fun σ => rename σ u)
  funext i
  repeat' first | rfl | exact Fin.elim0 i | refine Fin.cases ?_ ?_ i <;> clear i <;> try intro i

theorem atInput {u : HF.Formula 3}
    (law : Deriv Δ (rename orderSlots
      (pointwise (checked u) (rename (three 0 1 5) u))) k d)
    (src : Deriv Δ (rename orderSlots (bothNat (checked u))) k d)
    (a : price (bothNat (checked u)) + 128 ≤ k) (b : price (bothNat u) + 128 ≤ k) :
    Deriv Δ (last (bothNat u)) k (d+267) := by
  rw [← rightEq]
  rw [moveBoth] at src ⊢
  rw [movePoint] at law
  apply mapBoth law src
  · rw [← moveBoth,price,depth_rename]
    exact a
  · rw [← moveBoth,rightEq,last,price,depth_rename]
    exact b

end Q5Bounds.Frontend.SetProof.Search
