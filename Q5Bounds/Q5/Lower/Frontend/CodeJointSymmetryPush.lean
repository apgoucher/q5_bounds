import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryImage
import Q5Bounds.Q5.Lower.Frontend.CodeEquationFinish
import Q5Bounds.Q5.Lower.Frontend.CodePreparedPack

/-! # A triple in the image of a forcing certificate

Introduce the seven witnesses as a block using the actual mapped
condition, names and pair code. Apply the filter to the bounded
code, then cut its membership into Equation.put. This direction
does not require uniqueness of any graph value. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap)
open Certificate (tripleF)
open SetArithmetic (rename)
open GraphKit (depth)
open Prepared (closeBlock shiftSlots)
open Order.Compose (Goal done Hit)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n : Nat} {Γ : List (HF.Formula n)} {B g F H G p q x y a b k z : Fin n}
local notation "opair" => VonNeumannArithmetic.ordered

private theorem putCode (inner : Pf Γ (opair a b k) 48)
    (outer : Pf Γ (opair q k z) 48) (m : Pf Γ (.mem z G) (2^225+1024)) :
    Pf Γ (tripleF G q a b) (2^226) := by
  let M := HF.Formula.mem z G
  have t := Atoms.Equation.put (Order.extra M inner) (Order.extra M outer)
    (get (u:=M) List.mem_cons_self)
  exact (m.cut t).enlarge (of_decide_eq_true rfl) (by decide)

theorem push (h : Pf Γ (describe B g F H G) 0)
    (t : Pf Γ (tripleF g p x y) 24)
    (f : Pf Γ (entry F p q) (2^225))
    (l : Pf Γ (entry H x a) (2^225))
    (r : Pf Γ (entry H y b) (2^225))
    (inner : Pf Γ (opair a b k) 48)
    (outer : Pf Γ (opair q k z) 48)
    (m : Pf Γ (.mem z B) (2^225)) :
    Pf Γ (tripleF G q a b) (2^226) := by
  let σ : Fin (n+7) → Fin n :=
    Fin.cases k (Fin.cases b (Fin.cases a (Fin.cases q
      (Fin.cases y (Fin.cases x (Fin.cases p id))))))
  let d := shiftSlots n 7
  let R := row (d g) (d F) (d H) (d z) 6 5 4 3 2 1 0
  have facts : Goal Γ (row g F H z p x y q a b k) (2^225+96) :=
    (done t).leftRight ((done f).leftRight ((done l).leftRight
      ((done r).leftRight ((done inner).leftRight (done outer)))))
  have hit : Pf Γ (rename σ R) (2^225+96) := by
    dsimp only [R]
    rw [renRow]
    exact facts ((rowDepth ..).le.trans (by decide))
  have small : price (test g F H z) ≤ K := by rw [price,testDepth]; decide
  have code := closeBlock (r:=n) (m:=7) (f:=σ) (u:=R) hit small
  rw [show σ ∘ shiftSlots n 7 = id from rfl,renameId] at code
  have truth : Pf Γ (test g F H z) (2^225+180) := code
  have forward := (Hit.mk (atCode h z) (by
    simp only [Order.Compose.iffF,GraphKit.depth_and,depth,testDepth]
    decide)).right
  have mem := forward.ap (((done m).leftRight (done truth)) forward.assume.size)
  exact putCode inner outer (pad mem.pf (by decide))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
