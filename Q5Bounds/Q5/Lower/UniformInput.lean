import Q5Bounds.Q5.Lower.UniformCost
import Q5Bounds.Q5.Lower.MatrixEvalReply
import Q5Bounds.Q5.Lower.MatrixEvalLimit

/-! # Standard semantics of a fixed verifier with two parameters -/
namespace Q5Bounds.Q5.Lower.MatrixEval
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig fullModel)
open Item1IntrinsicQuantified (N)
open NumericalEndpoint (translate)
open WholenessProof (lang)
open private LaverWA0.NumericalEndpoint.standard LaverWA0.NumericalEndpoint.standard_satisfies
  from Q5Bounds.Compiler.Calibration

abbrev onPair (n z : Nat) : Env fullModel [N,N] [] :=
  ((Env.empty (M := fullModel)).pushBound (sort := N) z).pushBound (sort := N) n

theorem standard_pair (R : Fixed.Check) (n z : Nat) :
    GuardedInput.holds (translate R) n z ↔ R.satisfies (onPair n z) := by
  unfold GuardedInput.holds
  apply (NumericalEndpoint.translate_spec R _).trans
  apply (LaverWA0.NumericalEndpoint.standard_satisfies LaverWA0.NumericalEndpoint.standard R _).trans
  apply Iff.of_eq
  apply congrArg (fun e => R.satisfies e)
  exact Env.ext (fun v => by
    cases v with
    | here => rfl
    | there v => cases v with
      | here => rfl
      | there v => cases v) (fun v => nomatch v)

def data (n z : Nat) : Nat → Nat
  | 0 => n
  | 1 => z
  | _ => 0

/-- The branch for invalid proofs may certify rejection with arbitrarily
large tables. It must never reject a genuine request. -/
def Rejector (T : Theory lang) (bad : P) : Prop :=
  ∀ {p : Matrix}, RawEndpoint.Bounded p → ∀ D : Request T p,
    ∀ n L, ¬ bad.limited L (data n (ProofCode.input D))

def machine (bad : P) := P.either bad check

end Q5Bounds.Q5.Lower.MatrixEval
