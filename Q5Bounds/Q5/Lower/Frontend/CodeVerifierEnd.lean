import Q5Bounds.Q5.Lower.Frontend.CodeChainInput
import Q5Bounds.Q5.Lower.Frontend.CodeGroundUniversal
import Q5Bounds.Q5.Lower.Frontend.CodeRowLayout

/-! # Discharging all four inductions from the same raw background -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Foundation.Chain
variable {Ω : List (HF.Formula 1)} {Ξ : List (HF.Formula 5)}

/-- The additional facts are Pairing, four equality laws, the two
induction instances for forced equality, the verifier induction,
and induction to compare the order histories. -/
def verifierTheory (Ω : List (HF.Formula 1)) :=
  inputTheory (augment (closedAtInput Order.Change.law :: Ω))

theorem Background.verifier (b : Background Ω) :
    Background (verifierTheory Ω) := by
  have c : Background (closedAtInput Order.Change.law :: Ω) :=
    b.consClosed (Foundation.ordinary Order.Change.condition (by decide)
      (Order.Change.conditionDepth.trans (by decide))) le_rfl le_rfl
  exact (augmentBackground c).input

def TermConversion : Prop :=
  ∀ {B : SortContext sig} (x : MatrixEval.Arg B), GroundMatrix.Translation.TermAgreement x

theorem TermConversion.calibration (a : TermConversion) : Calibration :=
  Calibration.ofMatrix (GroundMatrix.Translation.ofTerms a).rule

end Q5Bounds.Frontend.SetProof
end
