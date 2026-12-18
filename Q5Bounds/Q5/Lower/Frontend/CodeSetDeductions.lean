import Q5Bounds.Q5.Lower.Frontend.CodeSetForceLogic
import Q5Bounds.Q5.Lower.Frontend.CodeSetProgress
import Q5Bounds.Q5.Lower.Frontend.CodeSetPrepare
import Q5Bounds.Q5.Lower.Frontend.CodeSetEqFinish
import Q5Bounds.Q5.Lower.Frontend.CodeSetOrder
import Q5Bounds.Q5.Lower.Frontend.CodeSetUniversal
import Q5Bounds.Q5.Lower.Frontend.CodeSetTheory
import Q5Bounds.Q5.Lower.Frontend.CodePositiveMatrix
import Q5Bounds.Q5.Lower.Frontend.CodeNumeralSet
import Q5Bounds.Q5.Lower.Frontend.CodeNumeralZero
import Q5Bounds.Q5.Lower.Frontend.CodeNumeralSucc

/-! # Compiling the three deductions with one forcing site

The line deduction is in the ordinary language of sets. The only
forced inputs it requires are the translations of its extra axioms.
The forcing laws are shared with the construction of the initial row.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth)
variable {Ω : List (HF.Formula 1)} {Ξ : List (HF.Formula 5)}

open Source.Forcing.Realize.Critical in
/-- The same matrix conversion is used for screening the input and for
reading the answer. Quotient extensionality has no open premises. -/
theorem Calibration.ofNumerals
    (h : Source.Deduction start (Positive.omegaSet base) (2^253) (2^253-1))
    (matrix : GroundMatrix.Rule) : Calibration :=
  Calibration.fromOmega Quot.Input.transferAtSetup h matrix

open Positive.NumeralSet in
theorem numeralSet : Source.Deduction start (Positive.omegaSet base) (2^253) (2^253-1) :=
  fromClosed (closeInduction successor)

theorem Calibration.ofMatrix (matrix : GroundMatrix.Rule) : Calibration :=
  Calibration.ofNumerals numeralSet matrix

end Q5Bounds.Frontend.SetProof
end
