import Q5Bounds.Q5.Lower.Frontend.ForcingSignedEntry
import Q5Bounds.Q5.Lower.Frontend.CodePreparedBlock

/-! Insert a first-projection row and lift an assignment graph over a new variable. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

namespace Calc
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Prepared (shiftSlots telescope openBlock)
variable {p v t w : Fin n}
local notation "ord" => VonNeumannArithmetic.ordered

theorem putFirst (a : Pf Γ (ord y x p) 24) (b : Pf Γ (ord p y w) 0) :
    Pf Γ (payload (formula .first) w U A B) 84 := by
  let L := andF (ord (2:Fin (n+3)) 1 0) (ord 0 2 w.succ.succ.succ)
  have g : Goal Γ (ex (ex (ex L))) (max 24 0+24+12+12+12) := by
    refine Goal.witness y ?_
    simp only [L, Line.rename_ex, Line.rename_and, Order.renameOrdered]
    refine Goal.witness x ?_
    simp only [Line.rename_ex, Line.rename_and, Order.renameOrdered]
    refine Goal.witness p ?_
    simp only [Line.rename_and, Order.renameOrdered]
    exact (done a).leftRight (done b)
  have t : payload (formula .first) w U A B = ex (ex (ex L)) := by
    simp only [payload, formula, Line.rename_ex, Line.rename_and, Order.renameOrdered]
    rfl
  rw [t]
  exact g (of_decide_eq_true rfl)

theorem putLift (a : Pf Γ (ord y x p) 24) (b : Pf Γ (ord p z w) 0)
    (r : Pf Γ (entry A x z) k) :
    Pf Γ (payload (formula .lift) w U A B) (k+1024) := by
  let L := andF (ord (3:Fin (n+4)) 2 1)
    (andF (ord 1 0 w.succ.succ.succ.succ) (entry A.succ.succ.succ.succ 2 0))
  have g : Goal Γ (ex (ex (ex (ex L)))) (max 24 (max 0 k+24)+24+12+12+12+12) := by
    refine Goal.witness y ?_
    simp only [L, Line.rename_ex, Line.rename_and, Order.renameOrdered, Order.renameEntry]
    refine Goal.witness x ?_
    simp only [Line.rename_ex, Line.rename_and, Order.renameOrdered, Order.renameEntry]
    refine Goal.witness p ?_
    simp only [Line.rename_ex, Line.rename_and, Order.renameOrdered, Order.renameEntry]
    refine Goal.witness z ?_
    simp only [Line.rename_and, Order.renameOrdered, Order.renameEntry]
    exact (done a).leftRight ((done b).leftRight (done r))
  have t : payload (formula .lift) w U A B = ex (ex (ex (ex L))) := by
    simp only [payload, formula, Line.rename_ex, Line.rename_and, Order.renameOrdered, Order.renameEntry]
    rfl
  rw [t]
  exact Force.pad (g (of_decide_eq_true rfl)) (by omega)

end Calc
end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
