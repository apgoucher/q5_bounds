import Q5Bounds.Q5.Lower.Frontend.CodeDiagonalRows
import Q5Bounds.Q5.Lower.Frontend.CodeDiagonalName
import Q5Bounds.Q5.Lower.Frontend.CodeDiagonalSwap
import Q5Bounds.Q5.Lower.Frontend.CodeJointHeadChoice

/-! # Fixing every raw set in the lower level at the chosen refinement -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

namespace Diagonal
open Decide
open Search.Reflection.Operation.Forward.Joint.Head (Level)
open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (fixes)
open Order.Compose.Joint.Ordinals (Inputs)
variable {c b L F H S r : Fin n}

theorem subset (high : CheckRank.Frame Γ b M) (level : Level Γ b M c L) :
    Pf Γ (sub L M) (2^120+1606) := by
  have i := Order.added (.mem 0 L.succ) Γ
  have u := down (y:=0) (high.map i) (carry i level.inside)
    (get (d:=0) List.mem_cons_self)
  exact (Order.Compose.done u).imp.all (of_decide_eq_true rfl)

/-- The active refinement and the table occur together before the two
graph checks. Use this exact table to control all low rows. -/
theorem fromTables (high : CheckRank.Frame Γ b M) (level : Level Γ b M c L)
    (I : Inputs Γ) (pairs : Order.pairLaw n ∈ Γ) (e : Pf Γ (ex (empty 0)) 512)
    (sep : Order.closed n (PathSeparate.sepF predicate) ∈ Γ)
    (table : Pf Γ (Table.defines S M b c p r) 0)
    (first : Pf Γ (graph .condition F M S) 0) (second : Pf Γ (graph .name H M F) 0) :
    Pf Γ (andF (fixes F L) (fixes H L)) (2^223+493) := by
  have o := pad (Order.Compose.ordOfReg level.frame.reg) (show 48 ≤ 512 by decide)
  let P := Reverse.pairClosure M
  let Q := sub L M
  have j := comp (Force.addContext Γ P) (Force.addContext _ Q)
  have k : Pf (Q :: P :: Γ) Q 0 := get List.mem_cons_self
  have u : Pf (Q :: P :: Γ) P 0 := get (.tail _ List.mem_cons_self)
  have a := level.frame.map j
  have w : Order.pairLaw n ∈ Q :: P :: Γ := .tail _ (.tail _ pairs)
  have l : LowIndex (Q :: P :: Γ) c S := by
    intro m Δ f i
    exact Table.fixesLow (I.map j) (extra Q (extra P o)) (extra Q (extra P table)) i
  have check := joint (.tail _ (.tail _ sep)) k u w
    (extra Q (extra P first)) (extra Q (extra P second)) (rows (S:=S) a k u w l) (tags F a k u w)
  have z := cite (extra P (subset high level)) (of_decide_eq_true rfl) (of_decide_eq_true rfl) check
  exact cite (Reverse.pairClosureOf high pairs e) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) z

end Diagonal
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
