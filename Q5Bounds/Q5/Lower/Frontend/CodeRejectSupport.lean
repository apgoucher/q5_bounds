import Q5Bounds.Q5.Lower.Frontend.CodeSetFinish

/-! # The answer register is absent from the rejection test

The register scan is on the test tree before either translation. It
does not evaluate literals or unfold the arithmetic graphs. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MatrixEval (E P Arg Op shift)
open MatrixEval.Limited
open SetArithmetic (Slots Symbols rename)

def absentE : E → Bool
  | .var i => i != 0
  | .lit _ => true
  | .bin _ a b => absentE a && absentE b

def absent : P → Bool
  | .eq a b | .lt a b => absentE a && absentE b
  | .both a b | .either a b | .imp a b | .iff a b => absent a && absent b
  | .all _ p | .ex _ p | .neg p => absent p

theorem absentReject : absent MatrixEval.reject = true := by decide +kernel

variable {B : SortContext sig} {x y z : Arg B} {ρ τ : Nat → Arg B}

private def Agree (ρ τ : Nat → Arg B) := ∀ i, i ≠ 0 → ρ i = τ i

private theorem Agree.lift (h : Agree ρ τ) : Agree (wks ρ) (wks τ) :=
  fun i hi => congrArg shift (h i hi)

private theorem Agree.bind (h : Agree ρ τ) (j : Nat) : Agree (assign ρ j) (assign τ j) := by
  intro i hi
  unfold assign
  rw [h i hi]

private theorem Agree.limit (h : Agree ρ τ) (a : E) (e : absentE a = true) :
    bound ρ a = bound τ a := by
  induction a with
  | var i => rw [bound,bound,h i (by simpa [absentE] using e)]
  | lit => rfl
  | bin _ x y ih jh =>
    rw [absentE,Bool.and_eq_true] at e
    rw [bound,bound,ih e.1,jh e.2]

private theorem Agree.term (h : Agree ρ τ) (a : E) (e : absentE a = true) (z : Arg B) :
    graph ρ z a = graph τ z a := by
  induction a generalizing B with
  | var i => rw [graph,graph,h i (by simpa [absentE] using e)]
  | lit => rfl
  | bin _ x y ih jh =>
    rw [absentE,Bool.and_eq_true] at e
    rw [graph,graph,h.limit x e.1,h.lift.limit y e.2,ih h.lift e.1,jh h.lift.lift e.2]

private theorem Agree.compare (h : Agree ρ τ) (a b : E) (e : (absentE a && absentE b) = true)
    (lt : Bool) : compareAt ρ a b lt = compareAt τ a b lt := by
  rw [Bool.and_eq_true] at e
  unfold compareAt
  rw [h.limit a e.1,h.lift.limit b e.2,h.lift.term a e.1,h.lift.lift.term b e.2]

/-- Register 0 may be reassigned before compiling without changing
any bound or operation graph in the resulting arithmetic formula. -/
private theorem Agree.program (h : Agree ρ τ) (p : P) (e : absent p = true) (L : Arg B) :
    compile L ρ p = compile L τ p := by
  induction p generalizing B with
  | eq a b => exact h.compare a b e false
  | lt a b => exact h.compare a b e true
  | neg p ih => rw [compile,compile,ih h e]
  | either p q ih jh | both p q ih jh | imp p q ih jh | iff p q ih jh =>
    rw [absent,Bool.and_eq_true] at e
    rw [compile,compile,ih h e.1,jh h e.2]
  | all i p ih | ex i p ih => rw [compile,compile,ih (h.bind i) e]

def repeated : Nat → Arg [N,N,N]
  | 0 | 1 => .bvar (.there (.there .here))
  | _ => numeral 0

theorem repeated_eq :
    compile top MatrixEval.registers MatrixEval.reject = compile top repeated MatrixEval.reject := by
  apply Agree.program _ _ absentReject
  intro i h
  rcases i with _|(_|i)
  · exact (h rfl).elim
  · rfl
  · rfl

end Q5Bounds.Frontend.SetProof.Rejection
end
