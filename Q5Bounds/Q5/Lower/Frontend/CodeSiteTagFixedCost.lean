import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagRank
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicRead

/-! # Size and literal registers of the fixed axioms -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row.Rejection
open MatrixEval.RejectPath (Pattern)
open Probe.Logic (cost compound)
open private Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.fixed
  from Q5Bounds.Q5.Lower.RejectRoot

def pattern (p : HF.Formula 0) : Pattern :=
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.fixed (WholenessProof.pureSentence p)

def literal : Pattern → Bool
  | .node a b => literal a && literal b
  | .lit i => decide (i ≤ 31)
  | _ => false

def safe (p : HF.Formula 0) : Prop :=
  literal (pattern p) = true ∧ compound (pattern p) = true ∧ cost (pattern p) ≤ 127000

theorem coreSafe (a : PureZFCore.Axiom) : safe (PureZFCore.sentence a) := by
  unfold safe; cases a <;> decide +kernel

theorem choiceSafe : safe WholenessProof.choiceFormula := by
  unfold safe; decide +kernel

theorem hugeSafe : safe Superhuge.unbounded := by
  unfold safe; decide +kernel

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
