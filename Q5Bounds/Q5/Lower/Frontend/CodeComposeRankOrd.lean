import Q5Bounds.Q5.Lower.Frontend.CodeComposeRankGraph

/-! # Every existing rank computation on an ordinal returns its argument -/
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

open Q5Bounds.Theory (ordinalFormula)
def F (s : Fin n) := (ordinalFormula s).imp (.all ((rank s.succ 0).imp (.eq 0 s.succ)))
def prev (s : Fin n) := HF.Formula.all ((HF.Formula.mem 0 s.succ).imp (F 0))

theorem renF (σ : Fin n → Fin m) (s : Fin n) :
    rename σ (F s) = F (σ s) := by
  simp only [F,rename,renOrd,renRank]; rfl

theorem renPrev (σ : Fin n → Fin m) (s : Fin n) :
    rename σ (prev s) = prev (σ s) := by
  rw [prev,rename,rename,rename,renF]; rfl

theorem fSize (s : Fin n) : depth (F s) ≤ 100 := by
  have a := rankSize s.succ 0
  have b := ordDepth s
  simp only [F,depth]; omega

def FixedPoint : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {s u x : Fin n}, EqEnv Γ →
    Pf Γ (prev s) 0 → Pf Γ (ordinalFormula s) 0 → Pf Γ (rank s u) 0 →
    Pf Γ (.mem x u) 0 → Pf Γ (.mem x s) 1024

def Contained : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {s u x : Fin n}, EqEnv Γ →
    Pf Γ (prev s) 0 → Pf Γ (ordinalFormula s) 0 → Pf Γ (rank s u) 0 →
    Pf Γ (.mem x s) 0 → Pf Γ (.mem x u) 1024

end Q5Bounds.Frontend.SetProof.Order.Compose.Rho
end
