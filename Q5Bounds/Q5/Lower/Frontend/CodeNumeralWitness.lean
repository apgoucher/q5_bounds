import Q5Bounds.Q5.Lower.Frontend.CodeNumberCases

/-! # Ground witnesses for the two clauses of inductiveness

The seed supplies a single inductive set. Its empty member and each
successor it supplies can also be used in all other inductive sets. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q b X : Fin n} {f : Fin n → Fin m}

namespace NumberCases

theorem includeNumber (t : Pf Γ (number a) 512) (k : Pf Γ (induct X) 0) :
    Pf Γ (.mem a X) 515 := by
  have g : Pf Γ ((induct X).imp (.mem a X)) 514 :=
    (t.allE X).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  exact ap g k

theorem nextMember (t : Pf Γ (number a) 512) (k : Pf Γ (induct X) 0) :
    Pf Γ (nextAt X a) 516 := by
  have step := k.right (of_decide_eq_true rfl)
  have g : Pf Γ ((HF.Formula.mem a X).imp (nextAt X a)) 26 :=
    (step.allE a).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  exact ap g (includeNumber t k)

private theorem extractZero (k : Pf Γ (induct X) 0) :
    Pf Γ (ex (empty 0)) 84 := by
  let P := andF (empty 0) (HF.Formula.mem 0 X.succ)
  have p : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have z := p.left (of_decide_eq_true rfl)
  exact (k.left (of_decide_eq_true rfl)).exE (z.exFresh (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem obtainZero (s : Pf Γ seed 0) : Pf Γ (ex (empty 0)) 512 := by
  let P := induct (0 : Fin (n+1))
  have k : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  exact pad (s.exE (q:=ex (empty 0)) (extractZero k) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

private theorem extractSucc (t : Pf Γ (number a) 512) (k : Pf Γ (induct X) 0) :
    Pf Γ (ex (successor a.succ 0)) 564 := by
  let P := andF (successor a.succ 0) (HF.Formula.mem 0 X.succ)
  have p : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have z := p.left (of_decide_eq_true rfl)
  exact (nextMember t k).exE (z.exFresh (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)

theorem obtainSucc (s : Pf Γ seed 0) (t : Pf Γ (number a) 512) :
    Pf Γ (ex (successor a.succ 0)) 612 := by
  let P := induct (0 : Fin (n+1))
  have k : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have v : Pf (P :: Γ.map (rename Fin.succ)) (number a.succ) 512 :=
    carry Atoms.Mem.bind t
  exact s.exE (extractSucc v k) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

end NumberCases

end Q5Bounds.Frontend.SetProof.Decide
end
