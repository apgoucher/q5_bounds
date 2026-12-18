import Q5Bounds.Q5.Lower.Frontend.CodeSearchTerm

/-! # Dropping the unused inner operand of a binary operation -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (Arg)
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (Slots rename two three)
open Q5Bounds.Theory
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.rename_comp Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m r : Nat} {Γ : List (HF.Formula n)} {w : Force.Site n}
    {B : SortContext sig} {a b : HF.Formula r}

private def reindex (s : Slots B [] n) (f : Fin n → Fin m) : Slots B [] m :=
  ⟨f ∘ s.bound, f ∘ s.free⟩

private theorem liftSlots (s : Slots B [] n) (f : Fin n → Fin m) :
    reindex s.up (Fin.cases 0 (Fin.succ ∘ f)) = (reindex s f).up := rfl

private theorem move {n m : Nat} (s : Slots B [] n) (z : Fin n) (f : Fin n → Fin m) :
    (t : Arg B) → rename f (valueAt s z t) = valueAt (reindex s f) (f z) t
  | .bvar i => by simp only [valueAt,SetArithmetic.graph]; rfl
  | .fvar i => nomatch i
  | .app Item1SchemaChallenge.Func.zero .nil => by
    simp only [valueAt,SetArithmetic.graph,Line.rename_comp]
    rfl
  | .app Item1SchemaChallenge.Func.succ (.cons a .nil) => by
    rw [valueAt,valueAt,SetArithmetic.graph,SetArithmetic.graph]
    change rename f (ex (andF (valueAt s.up 0 a) _)) = ex (andF _ _)
    rw [Line.rename_ex,Line.rename_and,move,liftSlots,Line.rename_comp,SetArithmetic.two_map]
    rfl
  | .app Item1SchemaChallenge.Func.add (.cons a (.cons b .nil)) => by
    rw [valueAt,valueAt,SetArithmetic.graph,SetArithmetic.graph]
    change rename f (ex (ex (andF (valueAt s.up.up 1 a)
      (andF (valueAt s.up.up 0 b) _)))) = ex (ex (andF _ (andF _ _)))
    rw [Line.rename_ex,Line.rename_ex,Line.rename_and,Line.rename_and,move,move,
      liftSlots,liftSlots,Line.rename_comp,SetArithmetic.three_map]
    rfl
  | .app Item1SchemaChallenge.Func.mul (.cons a (.cons b .nil)) => by
    rw [valueAt,valueAt,SetArithmetic.graph,SetArithmetic.graph]
    change rename f (ex (ex (andF (valueAt s.up.up 1 a)
      (andF (valueAt s.up.up 0 b) _)))) = ex (ex (andF _ (andF _ _)))
    rw [Line.rename_ex,Line.rename_ex,Line.rename_and,Line.rename_and,move,move,
      liftSlots,liftSlots,Line.rename_comp,SetArithmetic.three_map]
    rfl
termination_by t => t.size
decreasing_by all_goals simp only [FirstOrder.Term.size, Arguments.size]; omega

theorem earlierValue (s : Slots B [] n) (a : Arg B) :
    valueAt s.up.up 1 a = rename Fin.succ (valueAt s.up 0 a) := by
  rw [move]
  rfl

end Q5Bounds.Frontend.SetProof.Search.Reflection
end
