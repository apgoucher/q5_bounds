import Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
import Q5Bounds.Q5.Lower.Frontend.CodeLineGround
import Q5Bounds.Q5.Lower.Frontend.SatisfactionActive

noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line.Ground
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Source.Forcing Source.Forcing.Arithmetic.Test
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open MoveLive (formulaRank)
open CutoffCompactness ScopeCalculus
open private book_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth

open private depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

/-- Arguments in order are current line, request, universe, decoder,
term table, designated root, formula, assignment. Screening belongs to
the same premise as the book and the active row. -/
def premise (B : HF.Formula 1) : HF.Formula 8 :=
  andF (rename (fun _ => 1) B)
    (andF (rename (Atomic.five 1 2 3 4 5) bookF)
      (rename (Decoder.four 3 0 6 7) replay.line))

def response : HF.Formula 8 := rename (Decoder.four 2 3 6 7) satF

/-- Rank cost of forcing the simultaneous line implication. -/
def rowCost (b : Nat) := 18 + 4 * (86 + 4 * (b + 970))

theorem ranks8 {F : Ctx} {B : HF.Formula 1} {b : Nat} (smallB : depth B ≤ b)
    (η : Fin 12 → Raw F) :
    formulaRank (read (Restricted.test atomic (premise B)) η) ≤ rowCost b ∧
    formulaRank (read (Restricted.test atomic (.imp (premise B) response)) η) ≤ rowCost b ∧
    formulaRank (read (Restricted.test atomic response) η) ≤ rowCost b := by
  have r : depth replay.line ≤ 800 := by decide +kernel
  have a : depth satF ≤ 800 := by decide +kernel
  have l : depth (premise B) ≤ b + 969 := by
    simp only [premise,depth_and,depth_rename]
    have := book_depth
    omega
  have u : depth response ≤ 800 := by rw [response,depth_rename]; exact a
  have bound (φ : HF.Formula 8) (h : depth φ ≤ b + 970) :
      formulaRank (read (Restricted.test atomic φ) η) ≤ rowCost b := by
    apply (read_rank _ _).trans
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    exact (depth_bound _ _ _ _ _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 h) _)
  exact ⟨bound _ (by omega),bound _ (by rw [depth]; omega),bound _ (by omega)⟩

end Q5Bounds.Frontend.CodeInduction.Line.Ground
end
