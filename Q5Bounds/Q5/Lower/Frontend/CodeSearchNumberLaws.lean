import Q5Bounds.Q5.Lower.Frontend.CodeSearchReflectBase

/-! # Fixed laws for the numerical type of an arbitrary term graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force
variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}

def equal : HF.Formula 0 :=
  .all (.imp (number 0) (.all (.imp (.eq 0 1) (number 0))))

def zero : HF.Formula 0 := .all (.imp (empty 0) (number 0))

def succ : HF.Formula 0 :=
  .all (.all (.imp (number 0) (.imp (successor 0 1) (number 1))))

structure Ground (Γ : List (HF.Formula n)) : Prop where
  eqn : Pf Γ (Order.closed n equal) (80*T)
  base : Pf Γ (Order.closed n zero) (80*T)
  step : Pf Γ (Order.closed n succ) (80*T)

structure Forced (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n) : Prop where
  eqn : Pf Γ (tr w p Fin.elim0 equal) (80*T)
  base : Pf Γ (tr w p Fin.elim0 zero) (80*T)
  step : Pf Γ (tr w p Fin.elim0 succ) (80*T)

end Q5Bounds.Frontend.SetProof.Search.Reflection.NumberLaws
end
