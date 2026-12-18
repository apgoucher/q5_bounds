import Q5Bounds.Q5.Lower.Frontend.CodeRootTerms
import Q5Bounds.Q5.Lower.MatrixEvalLimited

/-! # Plugging numerical terms into the verifier

The lemmas here compute the translated syntax in an open proof. A
register can hold any term of the number sort. No standard-model
evaluation of a register or of a comparison is used. -/
namespace Q5Bounds.Frontend.CodeInduction.Root
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MatrixEval (Arg shift)
open NumericalEndpoint (translate liftKind)
open private LaverWA0.NumericalEndpoint.term LaverWA0.NumericalEndpoint.var
  from Q5Bounds.Compiler.Calibration

abbrev Env (B : SortContext sig) (F : Ctx) :=
  VariableSubstitution language (B.map liftKind) [] F

variable {F : Ctx} {B : SortContext sig}

def plug (β : Env B F) (p : MatrixEval.Limited.Form B) : Form F :=
  (translate p).substituteMapped β VariableSubstitution.empty

def val (β : Env B F) (x : Arg B) : Num F :=
  (LaverWA0.NumericalEndpoint.term x).substituteMapped β VariableSubstitution.empty

def extendAt (β : Env B F) (x : Num F) : Env (N :: B) F :=
  VariableSubstitution.cons x β

theorem val_top (β : Env B F) (x : Num F) :
    val (extendAt β x) MatrixEval.Limited.top = x := by
  unfold val MatrixEval.Limited.top
  rw [LaverWA0.NumericalEndpoint.term]
  rfl

private theorem tPlus (u v : Arg B) :
    LaverWA0.NumericalEndpoint.term (MatrixEval.Limited.plus u v) =
      .app (σ := language) .add (.cons (LaverWA0.NumericalEndpoint.term u)
        (.cons (LaverWA0.NumericalEndpoint.term v) .nil)) := by
  rw [MatrixEval.Limited.plus,LaverWA0.NumericalEndpoint.term]; rfl

private theorem tTimes (u v : Arg B) :
    LaverWA0.NumericalEndpoint.term (MatrixEval.Limited.times u v) =
      .app (σ := language) .mul (.cons (LaverWA0.NumericalEndpoint.term u)
        (.cons (LaverWA0.NumericalEndpoint.term v) .nil)) := by
  rw [MatrixEval.Limited.times,LaverWA0.NumericalEndpoint.term]; rfl

private theorem tSucc (u : Arg B) :
    LaverWA0.NumericalEndpoint.term (MatrixEval.Limited.succ u) =
      .app (σ := language) .succ (.cons (LaverWA0.NumericalEndpoint.term u) .nil) := by
  rw [MatrixEval.Limited.succ,LaverWA0.NumericalEndpoint.term]; rfl

private theorem shifted (u : Arg B) :
    LaverWA0.NumericalEndpoint.term (shift u) =
      (LaverWA0.NumericalEndpoint.term u).weakenBound Kind.num := by
  match u with
  | .bvar v =>
    change LaverWA0.NumericalEndpoint.term (.bvar (.there v) : Arg (N :: B)) = _
    rw [LaverWA0.NumericalEndpoint.term,LaverWA0.NumericalEndpoint.term]
    rfl
  | .fvar v => nomatch v
  | .app Item1SchemaChallenge.Func.zero .nil =>
    change LaverWA0.NumericalEndpoint.term (MatrixEval.Limited.numeral (B := N :: B) 0) = _
    rw [MatrixEval.Limited.numeral,LaverWA0.NumericalEndpoint.term,LaverWA0.NumericalEndpoint.term]
    rfl
  | .app Item1SchemaChallenge.Func.succ (.cons u .nil) =>
    change LaverWA0.NumericalEndpoint.term (MatrixEval.Limited.succ (shift u)) = _
    erw [tSucc,tSucc,shifted u]
    rfl
  | .app Item1SchemaChallenge.Func.add (.cons u (.cons v .nil)) =>
    change LaverWA0.NumericalEndpoint.term (MatrixEval.Limited.plus (shift u) (shift v)) = _
    erw [tPlus,tPlus,shifted u,shifted v]
    rfl
  | .app Item1SchemaChallenge.Func.mul (.cons u (.cons v .nil)) =>
    change LaverWA0.NumericalEndpoint.term (MatrixEval.Limited.times (shift u) (shift v)) = _
    erw [tTimes,tTimes,shifted u,shifted v]
    rfl
termination_by u.size
decreasing_by all_goals simp only [FirstOrder.Term.size,Arguments.size]; omega

theorem val_shift (β : Env B F) (x : Num F) (u : Arg B) :
    val (extendAt β x) (shift u) = val β u := by
  unfold val
  rw [shifted]
  have e := (FirstOrder.Term.substituteMapped_weakenBound Kind.num β
    VariableSubstitution.empty (LaverWA0.NumericalEndpoint.term u))
  have h := (congrArg (fun t : FirstOrder.Term language [.num] F .num => t.instantiateTop x) e).trans
    (FirstOrder.Term.instantiateTop_weakenBound x _)
  simp only [FirstOrder.Term.instantiateTop,FirstOrder.Term.substitute,Substitution.instantiateTop] at h
  erw [FirstOrder.Term.substituteMapped_comp] at h
  refine Eq.trans ?_ h
  congr 1
  · funext s v
    cases v with
    | here => rfl
    | there i => exact (FirstOrder.Term.instantiateTop_weakenBound x (β i)).symm
  · funext s v
    cases v

theorem plug_equal (β : Env B F) (x y : Arg B) :
    plug β (.equal x y) = .equal (val β x) (val β y) := rfl

theorem plug_lt (β : Env B F) (x y : Arg B) :
    plug β (RawEndpoint.lt x y) = lt (val β x) (val β y) := by
  unfold plug RawEndpoint.lt val lt
  rw [translate,translate]
  erw [tPlus,tSucc,shifted,shifted,LaverWA0.NumericalEndpoint.term]
  erw [← FirstOrder.Term.substituteMapped_weakenBound,← FirstOrder.Term.substituteMapped_weakenBound]
  rfl

theorem plug_open (β : Env B F) (x : Num F) (p : MatrixEval.Limited.Form (N :: B)) :
    ((translate p).substituteMapped
      (VariableSubstitution.liftBound (σ := language) Kind.num β)
      (VariableSubstitution.weakenBound (σ := language) Kind.num VariableSubstitution.empty)).instantiateTop x =
    plug (extendAt β x) p := by
  simp only [Formula.instantiateTop,Formula.substitute,Substitution.instantiateTop,plug]
  erw [Formula.substituteMapped_comp]
  congr 1
  · funext s v
    cases v with
    | here => rfl
    | there i => exact FirstOrder.Term.instantiateTop_weakenBound x (β i)
  · funext s v
    cases v

theorem val_succ (β : Env B F) (x : Arg B) :
    val β (MatrixEval.Limited.succ x) = succ (val β x) := by
  unfold val; rw [tSucc]; rfl

theorem val_plus (β : Env B F) (x y : Arg B) :
    val β (MatrixEval.Limited.plus x y) = plus (val β x) (val β y) := by
  unfold val; rw [tPlus]; rfl

end Q5Bounds.Frontend.CodeInduction.Root
