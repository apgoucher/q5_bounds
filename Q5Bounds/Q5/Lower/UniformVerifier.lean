import Q5Bounds.Q5.Lower.UniformInput
import Q5Bounds.Q5.Lower.MatrixEvalLimited

/-! # One search bound for every auxiliary quantifier

The clock bounds the answer n. The search bound L and the proof checker
tables are quantified inside the arithmetic test, without any such bound.
-/

namespace Q5Bounds.Q5.Lower.MatrixEval
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1IntrinsicQuantified (N)
open NumericalEndpoint (translate)

def registers : Nat → Arg [N,N,N]
  | 0 => .bvar (.there .here)
  | 1 => .bvar (.there (.there .here))
  | _ => Limited.numeral 0

theorem values_input (n z L : Nat) :
    Limited.values (bind (onPair n z) L) registers = data n z := by
  funext i
  match i with
  | 0 | 1 | _+2 => rfl

def verifier (bad : P) : Fixed.Check :=
  .existsE N (Limited.compile Limited.top registers (machine bad))

theorem shape (bad : P) : RawEndpoint.SigmaOne (verifier bad) :=
  .ex (.bounded (Limited.bounded ..))

theorem run (bad : P) (n z : Nat) :
    GuardedInput.holds (translate (verifier bad)) n z ↔
    ∃ L, bad.limited L (data n z) ∨ check.limited L (data n z) := by
  rw [standard_pair]
  change (∃ L, (Limited.compile Limited.top registers (machine bad)).satisfies
      (bind (onPair n z) L)) ↔ _
  apply exists_congr
  intro L
  rw [Limited.spec,values_input]
  rfl

end Q5Bounds.Q5.Lower.MatrixEval
