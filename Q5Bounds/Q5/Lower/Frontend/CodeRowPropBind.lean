import Q5Bounds.Q5.Lower.Frontend.CodeRowTests
import Q5Bounds.Q5.Lower.Frontend.CodeLogicRowTests

/-! # Supplying the witnesses for a decoder test

The assignment σ may reuse slots. The proof discharges the first slot
at each step. The final assignment keeps the last n entries of σ.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_rename)
open private Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n l d : Nat} {Γ : List (HF.Formula l)}

namespace Children

theorem introSlots (m : Nat) (σ : Fin (n+m) → Fin l) {p : HF.Formula (n+m)}
    (h : D Γ (rename σ p) d) (small : depth p + 3*m ≤ 2000) :
    D Γ (rename (σ ∘ up m) (bindSlots m p)) (d+12*m) := by
  induction m generalizing d with
  | zero => exact h
  | succ m ih =>
    let τ : Fin (n+m) → Fin l := σ ∘ Fin.succ
    have w : D Γ (rename τ (ex p)) (d+12) := by
      rw [Line.rename_ex]
      apply Deriv.exI (σ 0)
      · have eq : atSlot (σ 0) ∘ Fin.cases 0 (Fin.succ ∘ τ) = σ :=
          funext (Fin.cases rfl (fun _ => rfl))
        rw [Line.rename_comp,eq]
        exact h
      · rw [price,depth_ex,depth_rename,cap]
        omega
    rw [bindSlots, show d+12*(m+1) = d+12+12*m by omega]
    exact ih τ w (by rw [depth_ex]; omega)

end Children

namespace Row
open Children (D bindSlots up)

theorem Propositional.introTest (w : Propositional.Layout) (k : Nat) (hk : k < 20)
    (σ : Fin 22 → Fin l)
    (h : D Γ (rename σ (Propositional.table (Propositional.atCode w k)
      (Propositional.schema k))) d) :
    D Γ (rename (σ ∘ up 12) (Propositional.test w k)) (d+144) := by
  exact Children.introSlots (n:=10) 12 σ h
    (Nat.add_le_add_right (Propositional.localTag w k hk).bound _ |>.trans (by decide))

theorem Quantified.introMatrix (k : Nat) (hk : k < 7) (σ : Fin 18 → Fin l)
    (h : D Γ (rename σ (Quantified.matrix k)) d) :
    D Γ (rename (σ ∘ up 8) (bindSlots 8 (Quantified.matrix k))) (d+96) := by
  exact Children.introSlots (n:=10) 8 σ h
    (Nat.add_le_add_right (Quantified.checkedMatrix k hk).bound _ |>.trans (by decide))

end Row
end Q5Bounds.Frontend.SetProof
end
