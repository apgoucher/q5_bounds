import Q5Bounds.Q5.Lower.Frontend.ForcingJointOrdinal

/-! # Ordinal comparison from equality, extensionality and two set inductions

The outer induction proves that each ordinal avoids itself and is
comparable with every ordinal. It needs no facts about the rank hierarchy.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (inLevelF dep_in regularF)
open Q5Bounds.Theory (ordinalFormula)
open Force (N carry)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
open Ordinals (gap against comparable priorY inner renAgainst)

def claim (x : Fin n) :=
  (ordinalFormula x).imp (andF (N (.mem x x)) (comparable x))

def priorX (x : Fin n) := HF.Formula.all ((HF.Formula.mem 0 x.succ).imp (claim 0))
def outer : HF.Formula 1 := claim 0

theorem claimDepth (x : Fin n) : depth (claim x) ≤ 100 := by
  have i := ordDepth x
  have j := ordDepth (0 : Fin (n+1))
  simp only [claim,comparable,against,gap,N,depth_and,depth]
  omega

theorem priorDepth (x : Fin n) : depth (priorX x) ≤ 104 := by
  have h := claimDepth (0 : Fin (n+1))
  simp only [priorX,depth]
  omega

theorem renClaim (f : Fin n → Fin m) (x : Fin n) :
    rename f (claim x) = claim (f x) := by
  simp only [claim,comparable,N,rename,Line.rename_and,renOrd,renAgainst]
  rfl

theorem renPriorX (f : Fin n → Fin m) (x : Fin n) :
    rename f (priorX x) = priorX (f x) := by
  rw [priorX,rename,rename,renClaim]
  rfl

structure Inputs (Γ : List (HF.Formula n)) : Prop where
  equality : EqEnv Γ
  ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ
  left : closed n (close (inductionF outer)) ∈ Γ
  right : closed n (close (inductionF inner)) ∈ Γ

theorem Inputs.map (h : Inputs Γ) (j : Force.extend f Γ Δ) : Inputs Δ := by
  have c (u : HF.Formula 0) (i : closed n u ∈ Γ) : closed m u ∈ Δ := by
    have v := j _ i
    rw [closed,Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0
      from funext (fun t => t.elim0)] at v
    exact v
  exact ⟨h.equality.map j,c _ h.ext,c _ h.left,c _ h.right⟩

theorem priorAt (h : Pf Γ (priorX x) 0) (ox : Pf Γ (ordinalFormula x) 0)
    (u : Pf Γ (.mem y x) 24) :
    Hit Γ (andF (N (.mem y y)) (comparable y)) 129 := by
  have l := (Hit.mk h (small (priorDepth ..))).atSlot y
  rw [rename,renClaim] at l
  exact (l.ap u).ap (ordinalDown ox u)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
end
