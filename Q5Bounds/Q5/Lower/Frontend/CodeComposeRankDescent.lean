import Q5Bounds.Q5.Lower.Frontend.CodeComposeRankOrdRight
import Q5Bounds.Q5.Lower.Frontend.CodeOrderDoubleton
import Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoinBase

/-! # Descending within one child's ordinal rank -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Rho
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Force (Pf get ap pad)
open Q5Bounds.Theory (ordinalFormula)
variable {n : Nat} {Γ : List (HF.Formula n)} {x w z : Fin n}

theorem stepOrd (eq : EqEnv Γ) (o : Pf Γ (ordinalFormula w) 160)
    (h : Pf Γ (step x w) 24) : Pf Γ (ordinalFormula x) 512 := by
  have low := ordinalDown (extra (.mem x w) o)
    (get (d:=0) (u:=.mem x w) List.mem_cons_self)
  have a := eq.push (.eq x w)
  have same := a.symm (get (d:=0) (u:=.eq x w) List.mem_cons_self)
  have imp := a.substitute (ordinalFormula (0 : Fin 1)) (of_decide_eq_true rfl)
    (fun _ => w) (fun _ => x) (fun _ => same)
  rw [renOrd,renOrd] at imp
  have high := ap imp (extra (.eq x w) o)
  exact pad (Decide.Graph.casesOr ⟨h,of_decide_eq_true rfl⟩ (small (ordDepth x))
    low high) (by decide)

theorem stepMem (eq : EqEnv Γ) (o : Pf Γ (ordinalFormula w) 160)
    (h : Pf Γ (step x w) 24) (m : Pf Γ (.mem z x) 0) : Pf Γ (.mem z w) 512 := by
  have low := trans (extra (.mem x w) o)
    (get (d:=0) (u:=.mem x w) List.mem_cons_self) (extra _ m)
  have a := eq.push (.eq x w)
  have high := ap (a.mem (a.refl z) (get (d:=0) List.mem_cons_self)) (extra _ m)
  exact pad (Order.orCases h low high (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Rho
end
