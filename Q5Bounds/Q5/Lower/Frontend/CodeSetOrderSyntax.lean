import Q5Bounds.Q5.Lower.Frontend.CodeSetAtoms
import Q5Bounds.Q5.Lower.Frontend.CodeSetTheory

/-! # Substitution for the recursive order relation

The formula for the order uses an existentially quantified history.
Changing the free variables preserves the stage arguments in both
the history and the final step of that recursion.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename)
open GraphKit.Orders (relationF carrierF edgeF setF)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m : Nat}

theorem renameOrdered (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (ordered x y z) = ordered (f x) (f y) (f z) := rfl

theorem renameEntry (f : Fin n → Fin m) (g x y : Fin n) :
    rename f (entry g x y) = entry (f g) (f x) (f y) := rfl

private theorem level (f : Fin n → Fin m) (p s : Fin n) :
    rename f (GraphKit.Orders.inLevelF p s) = GraphKit.Orders.inLevelF (f p) (f s) := by
  simp only [GraphKit.Orders.inLevelF,Line.rename_ex,Line.rename_and,Line.rename_comp,
    SetArithmetic.two_map]
  rfl

private theorem cut (f : Fin n → Fin m) (p s t : Fin n) :
    rename f (GraphKit.Orders.cutF p s t) = GraphKit.Orders.cutF (f p) (f s) (f t) := by
  simp only [GraphKit.Orders.cutF,Line.rename_and,rename,level]
  rfl

private theorem coord (f : Fin n → Fin m) (p : Fin n) :
    rename f (GraphKit.Orders.coordinateF p) = GraphKit.Orders.coordinateF (f p) := by
  rw [GraphKit.Orders.coordinateF,Line.rename_comp]
  rfl

private theorem step (f : Fin n → Fin m) (g s p q : Fin n) :
    rename f (GraphKit.Orders.stepF g s p q) =
      GraphKit.Orders.stepF (f g) (f s) (f p) (f q) := by
  simp only [GraphKit.Orders.stepF,Line.rename_ex,Line.rename_and,Line.rename_comp,
    rename,level,cut,coord]
  rfl

theorem renameRelation (f : Fin n → Fin m) (s p q : Fin n) :
    rename f (relationF s p q) = relationF (f s) (f p) (f q) := by
  simp only [relationF,StageTest.template,StageTest.historyTemplate,Line.rename_ex,
    Line.rename_and,rename,step]
  rfl

theorem renameCarrier (s p : Fin n) : rename (two p s) carrierF = relationF s p p :=
  renameRelation _ _ _ _

def body (s z : Fin n) : HF.Formula (n+2) :=
  andF (ordered 1 0 z.succ.succ) (andF (relationF s.succ.succ 1 0) (relationF s.succ.succ 0 0))

theorem renameEdge (s z : Fin n) : rename (two z s) edgeF = ex (ex (body s z)) := by
  simp only [edgeF,Line.rename_ex,Line.rename_and,renameOrdered,renameRelation]
  rfl

theorem fillBody (s z p q : Fin n) :
    rename (atSlot q) (rename (Fin.cases 0 (Fin.succ ∘ atSlot p)) (body s z)) =
      andF (ordered p q z) (andF (relationF s p q) (relationF s q q)) := by
  simp only [body,Line.rename_and,renameOrdered,renameRelation]
  rfl

theorem bodyDepth (s z : Fin n) : depth (ex (ex (body s z))) ≤ 420 := by
  rw [← renameEdge,depth_rename]
  exact GraphKit.Orders.dep_edge

end Q5Bounds.Frontend.SetProof.Order
end
