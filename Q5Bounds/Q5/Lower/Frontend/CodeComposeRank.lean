import Q5Bounds.Q5.Lower.Frontend.CodeComposeCompute
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphRankTransfer

/-! # The induction predicate for uniqueness of rank -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Rho
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex rankFormula)
open Force (Pf K get ap pad)
open SetArithmetic (rename two)
open Measure.Pinned (binary)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {x y z u v w g s t : Fin n} {σ : Fin n → Fin m}

/-- The order of arguments matches the level computation. -/
def rank (s u : Fin n) := binary rankFormula u s

theorem renRank (σ : Fin n → Fin m) (s u : Fin n) :
    rename σ (rank s u) = rank (σ s) (σ u) := by
  rw [rank,Measure.Pinned.renBinary]; rfl

theorem rankSize (s u : Fin n) : depth (rank s u) ≤ 60 := by
  rw [rank,binary,depth_rename]; decide +kernel

def holds (s : Fin n) := HF.Formula.all (.all ((rank s.succ.succ 1).imp
  ((rank s.succ.succ 0).imp (.eq 1 0))))
def prior (s : Fin n) := HF.Formula.all ((HF.Formula.mem 0 s.succ).imp (holds 0))
def Q : HF.Formula 1 := holds 0

theorem renHolds (σ : Fin n → Fin m) (s : Fin n) :
    rename σ (holds s) = holds (σ s) := by
  simp only [holds,rename,renRank]; rfl

theorem renPrior (σ : Fin n → Fin m) (s : Fin n) :
    rename σ (prior s) = prior (σ s) := by
  rw [prior,rename,rename,rename,renHolds]; rfl

theorem holdDepth (s : Fin n) : depth (holds s) ≤ 70 := by
  have a := rankSize s.succ.succ 1
  have b := rankSize s.succ.succ 0
  simp only [holds,depth]; omega

def gain (t u : Fin n) := ex (andF (rank t.succ 0) (.mem 0 u.succ))

end Q5Bounds.Frontend.SetProof.Order.Compose.Rho
end
