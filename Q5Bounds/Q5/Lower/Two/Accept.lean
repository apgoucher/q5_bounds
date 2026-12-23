-- Adapted from hzy’s two-superhuge/lean/Two/Accept.lean in hzyhhzy/laver-table-results.
import Q5Bounds.Q5.Lower.Frontend.CodeSetPrice

namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_rename)
open SetArithmetic (rename)
open private Line.rename_number Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

private theorem readGuardedClause {n k} {Γ : List (HF.Formula n)}
    (i : Fin n) (v : HF.Formula 1) (room : 2^248 ≤ k)
    (a : Deriv Γ (rename (fun _ => i) (andF (number 0) (.imp v .bot))) k 0)
    (b : depth (andF (number 0) (.imp v .bot)) ≤ 2^245) :
    Deriv Γ (number i) k 24 ∧ Deriv Γ ((rename (fun _ => i) v).imp .bot) k 24 := by
  have sm : price (rename (fun _ => i) (andF (number 0) (.imp v .bot))) ≤ k := by
    rw [price,depth_rename]
    omega
  rw [Line.rename_and,Line.rename_number] at a sm
  exact ⟨a.left sm,a.right sm⟩

theorem readGuarded {n k} {Γ : List (HF.Formula n)}
    (i : Fin n) (room : 2^248 ≤ k)
    (a : Deriv Γ (rename (fun _ => i) Line.acceptable) k 0) :
    Deriv Γ (number i) k 24 ∧
    Deriv Γ ((rename (fun _ => i) (Line.searchF MatrixEval.reject)).imp .bot) k 24 :=
  readGuardedClause i (Line.searchF MatrixEval.reject) room a Line.acceptable_depth245

private theorem readGuardedDepth (v : HF.Formula 1)
    (s : depth (andF (number 0) (.imp v .bot)) ≤ 2^245) : depth v ≤ 2^245 := by
  rw [depth_and,depth] at s
  omega

theorem guardedSearchDepth : depth (Line.searchF MatrixEval.reject) ≤ 2^245 :=
  readGuardedDepth _ Line.acceptable_depth245

end Q5Bounds.Frontend.SetProof
