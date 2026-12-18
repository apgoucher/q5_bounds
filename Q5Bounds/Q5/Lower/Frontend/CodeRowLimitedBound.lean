import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedExpr
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedRows

/-! # Renaming the bounds in a strict comparison

The graph of a shifted expression ignores the new variable. Thus the
witness chosen for the positive difference in the comparison leaves all
of the expression's old arguments unchanged. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Cap
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open GraphKit (depth depth_rename)
open SetArithmetic (rename Slots)
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (Arg)
open Search.Reflection (valueAt)
open private Search.Reflection.move Search.Reflection.reindex
  from Q5Bounds.Q5.Lower.Frontend.CodeSearchTermRename
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
variable {n m : Nat} {B : SortContext sig}
open Item1IntrinsicQuantified (N)
open MatrixEval (shift)

theorem mapped (f : Fin n → Fin m) (s : Slots B [] n) (a : Arg B) :
    rename (upSlot f) (valueAt s.up 0 a) =
      valueAt (Search.Reflection.reindex s f).up 0 a := by
  rw [Search.Reflection.move]
  rfl

theorem mappedSize (f : Fin n → Fin m) (s : Slots B [] n) (a : Arg B) :
    depth (valueAt (Search.Reflection.reindex s f).up 0 a) = depth (valueAt s.up 0 a) := by
  rw [← mapped,depth_rename]

theorem shifted {n} (s : Slots B [] n) (w : Slots (N::B) [] n)
    (h : ∀ i, w.bound (.there i) = s.bound i) (z : Fin n) :
    (t : Arg B) → valueAt w z (shift t) = valueAt s z t
  | .bvar i => by
    change valueAt w z (.bvar (.there i)) = _
    rw [valueAt,valueAt,SetArithmetic.graph,SetArithmetic.graph,h]
  | .fvar i => nomatch i
  | .app Item1SchemaChallenge.Func.zero .nil => by
    change valueAt w z (.app (σ:=sig) Item1SchemaChallenge.Func.zero .nil) = _
    rw [valueAt,valueAt,SetArithmetic.graph,SetArithmetic.graph]
  | .app Item1SchemaChallenge.Func.succ (.cons a .nil) => by
    change valueAt w z (.app (σ:=sig) Item1SchemaChallenge.Func.succ (.cons (shift a) .nil)) = _
    rw [valueAt,valueAt,SetArithmetic.graph,SetArithmetic.graph]
    change ex (andF (valueAt w.up 0 (shift a)) _) = ex (andF (valueAt s.up 0 a) _)
    rw [shifted s.up w.up (fun i => congrArg Fin.succ (h i))]
  | .app Item1SchemaChallenge.Func.add (.cons a (.cons b .nil)) => by
    change valueAt w z (.app (σ:=sig) Item1SchemaChallenge.Func.add (.cons (shift a) (.cons (shift b) .nil))) = _
    rw [valueAt,valueAt,SetArithmetic.graph,SetArithmetic.graph]
    change ex (ex (andF (valueAt w.up.up 1 (shift a)) (andF (valueAt w.up.up 0 (shift b)) _))) =
      ex (ex (andF (valueAt s.up.up 1 a) (andF (valueAt s.up.up 0 b) _)))
    have u : ∀ i, w.up.up.bound (.there i) = s.up.up.bound i :=
      fun i => congrArg Fin.succ (congrArg Fin.succ (h i))
    rw [shifted s.up.up w.up.up u,shifted s.up.up w.up.up u]
  | .app Item1SchemaChallenge.Func.mul (.cons a (.cons b .nil)) => by
    change valueAt w z (.app (σ:=sig) Item1SchemaChallenge.Func.mul (.cons (shift a) (.cons (shift b) .nil))) = _
    rw [valueAt,valueAt,SetArithmetic.graph,SetArithmetic.graph]
    change ex (ex (andF (valueAt w.up.up 1 (shift a)) (andF (valueAt w.up.up 0 (shift b)) _))) =
      ex (ex (andF (valueAt s.up.up 1 a) (andF (valueAt s.up.up 0 b) _)))
    have u : ∀ i, w.up.up.bound (.there i) = s.up.up.bound i :=
      fun i => congrArg Fin.succ (congrArg Fin.succ (h i))
    rw [shifted s.up.up w.up.up u,shifted s.up.up w.up.up u]
termination_by t => t.size
decreasing_by all_goals simp only [FirstOrder.Term.size, Arguments.size]; omega

theorem formulaLt (s : Slots B [] n) (i : Variable B N) (a : Arg B) :
    SetArithmetic.formula ArithmeticPath.canonical s (RawEndpoint.lt (.bvar i) a) =
      ltGraph (s.bound i) (valueAt s.up 0 a) := by
  rw [ltExpr,ltGraph,Search.Reflection.move]
  apply congrArg (cmp (s.bound i))
  exact shifted _ _ (fun _ => rfl) _ a

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Cap
end
