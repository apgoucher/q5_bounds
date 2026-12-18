import Q5Bounds.Q5.Lower.Frontend.CodeSetSpecialise
import Q5Bounds.Q5.Lower.Frontend.CodePreparedBlock

/-! # Reusing an open universal deduction under a later assignment -/
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0
open SetArithmetic (rename)
open GraphKit (depth)
open Prepared (shiftSlots)

def universals (n : Nat) : (m : Nat) → HF.Formula (n+m) → HF.Formula n
  | 0, p => p
  | m+1, p => universals n m (.all p)

variable {n m l d k : Nat} {Γ : List (HF.Formula l)}

theorem universalsDepth (p : HF.Formula (n+m)) :
    depth (universals n m p) = depth p + m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [universals, ih, depth]; omega

/-- The last n slots keep their values. Each of the m new arguments
    is chosen in the destination context. Slots can coincide. -/
theorem Deriv.specialiseBlock {p : HF.Formula (n+m)} {ρ : Fin n → Fin l}
    (a : Deriv Γ (rename ρ (universals n m p)) k d) (σ : Fin (n+m) → Fin l)
    (old : ∀ i, σ (shiftSlots n m i) = ρ i)
    (room : price p + 4*m ≤ k) :
    Deriv Γ (rename σ p) k (d+2*m) := by
  induction m with
  | zero =>
    have e : σ = ρ := funext old
    rw [e]
    exact a
  | succ m ih =>
    have b := ih (p:=.all p) a (σ ∘ Fin.succ) old
      (by simp only [price, depth] at room ⊢; omega)
    have c := b.specialise (σ 0) (by simp only [price,depth] at room ⊢; omega)
    erw [show Fin.cases (σ 0) (σ ∘ Fin.succ) = σ from
      funext (Fin.cases rfl fun _ => rfl)] at c
    exact c.enlarge le_rfl (by omega)

end Q5Bounds.Frontend.SetProof
