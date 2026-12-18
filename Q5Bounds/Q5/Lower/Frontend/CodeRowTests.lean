import Q5Bounds.Q5.Lower.Frontend.CodeRowCases
import Q5Bounds.Q5.Lower.Frontend.CodeRowOpen
import Q5Bounds.Q5.Lower.Frontend.CodeRowSigns

/-! # Closing the twenty propositional cases in the initial branch

The assigned slots are syntactic indices for formula codes. Each test
binds the twelve available witnesses, retaining the same universe,
decoder and assignment. The root slot is the original conclusion.
-/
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
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

namespace Children
variable {b e : Nat} {a σ : Fin n}

def up : (j : Nat) → Fin n → Fin (n+j)
  | 0, i => i
  | j+1, i => (up j i).succ

def bindSlots : (j : Nat) → HF.Formula (n+j) → HF.Formula n
  | 0, p => p
  | j+1, p => bindSlots j (ex p)

theorem Solves.bindSlotsAt (j : Nat) {p : HF.Formula (n+j)}
    (h : Solves (up j ∘ s) (up j a) (up j σ) p b d) (small : b+3*j ≤ 2000) :
    Solves s a σ (bindSlots j p) (b+3*j) (d+48*j) := by
  induction j generalizing b d with
  | zero => exact h
  | succ j ih =>
    have u : Solves (up j ∘ s) (up j a) (up j σ) (ex p) (b+3) (d+48) :=
      Solves.bind h (by omega)
    rw [bindSlots, show b + 3 * (j+1) = b+3+3*j by omega,
      show d + 48 * (j+1) = d+48+48*j by omega]
    exact ih u (by omega)

end Children

namespace Row
open MatrixEval.RejectPath
open Children (D Solves answer up bindSlots)
namespace Propositional

structure Layout where
  slot : Nat → Pattern → Fin 22
  root : ∀ k, k < 20 → slot k (Pattern.logical k) = up 12 (3 : Fin 10)

def atCode (w : Layout) (k : Nat) (p : Pattern) : HF.Formula 22 :=
  answer (up 12 ∘ placement) (w.slot k p) (up 12 (2 : Fin 10))

def test (w : Layout) (k : Nat) : HF.Formula 10 :=
  bindSlots 12 (table (atCode w k) (schema k))

theorem localTag (w : Layout) (k : Nat) (hk : k < 20) :
    Solves (up 12 ∘ placement) (up 12 (3 : Fin 10)) (up 12 (2 : Fin 10))
      (table (atCode w k) (schema k)) 851 396 := by
  have low : Small (atCode w k) := fun p => Children.answerDepth _ _ _
  refine ⟨tableDepth low _ (checked ⟨k,hk⟩).1,?_⟩
  intro Γ _ i
  have h : D Γ (table (atCode w k) (schema k)) 0 :=
    (Deriv.hyp i).enlarge (Nat.zero_le _) le_rfl
  have u := sound hk low h
  rw [atCode,w.root k hk] at u
  exact u

end Propositional

end Row
end Q5Bounds.Frontend.SetProof
end
