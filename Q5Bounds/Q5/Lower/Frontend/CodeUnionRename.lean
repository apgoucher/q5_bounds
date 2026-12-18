import Q5Bounds.Q5.Lower.Frontend.CodeUnionClose

/-! # Renaming the three Collection matrices through the output binder -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.RawCollect
open LaverWA0
open CodeInduction
open Atoms.Equation (cell conditional forEach renCert)
open Force (Site)
open SetArithmetic (rename)
open VonNeumannArithmetic (ex)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m : Nat} {w : Site n} {s D u W : Fin n}

private def under (f : Fin n → Fin m) : Fin (n+1) → Fin (m+1) := Fin.cases 0 (Fin.succ ∘ f)

private theorem renEx (f : Fin n → Fin m) (P : HF.Formula (n+1)) :
    rename f (ex P) = ex (rename (under f) P) := rfl

private theorem renCond (f : Fin n → Fin m) (P : HF.Formula (n+1)) :
    rename (under f) (conditional P) = conditional (rename (under f) P) := by
  rw [conditional,rename,conditional,Line.rename_comp,← renEx,Line.rename_comp]
  rfl

private theorem renEach (f : Fin n → Fin m) (A B : Fin n) (P : HF.Formula (n+2)) :
    rename f (forEach A B P) = forEach (f A) (f B) (rename (under (under f)) P) := rfl

private theorem renCell (f : Fin n → Fin m) :
    rename (under (under f)) (cell w s u) = cell (w.map f) (f s) (f u) := by
  rw [cell,renCond,renCert]
  rfl

private theorem renRow (f : Fin n → Fin m) :
    rename f (Atoms.Equation.row w D s u W) =
      Atoms.Equation.row (w.map f) (f D) (f s) (f u) (f W) := by
  rw [Atoms.Equation.row,renEach,renCell]
  rfl

private theorem renBlock (f : Fin n → Fin m) :
    rename f (Atoms.Equation.block w D s W) =
      Atoms.Equation.block (w.map f) (f D) (f s) (f W) := by
  rw [Atoms.Equation.block,renEach,renRow]
  rfl

theorem insertBound (w : Site n) (s u : Fin n) :
    rename (omitBound n) (cell w s u) = cell (w.map Fin.succ) s.succ u.succ := by
  rw [show omitBound n = under (under Fin.succ) from
    funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl)),renCell]

theorem rowBound (w : Site (n+2)) (D s : Fin (n+2)) :
    rename (omitBound n) (Atoms.Equation.row w D s 1 0) =
      Atoms.Equation.row (w.map (omitBound n)) (omitBound n D) (omitBound n s) 1 0 :=
  renRow _

theorem blockBound (w : Site (n+2)) (D : Fin (n+2)) :
    rename (omitBound n) (Atoms.Equation.block w D 1 0) =
      Atoms.Equation.block (w.map (omitBound n)) (omitBound n D) 1 0 :=
  renBlock _

end Q5Bounds.Frontend.SetProof.RawCollect
end
