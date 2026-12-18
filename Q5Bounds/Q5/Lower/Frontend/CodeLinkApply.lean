import Q5Bounds.Q5.Lower.Frontend.CodeLinkGoal
import Q5Bounds.Q5.Lower.Frontend.CodeLinkAcceptReject

/-! # Separating the forcing construction from the numerical input check -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize
open SetArithmetic (Holds)
open private Line.read_imp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

/-- The input occurs once as a free variable in the sense of arity.
No occurrence is an external code numeral. -/
def construction : HF.Formula 1 := .imp Line.acceptable requestF

theorem applyConstruction
    (producer : Deduction start (Line.read construction input) (2^256) (2^256-254))
    (step : Deduction Accept.inductionScope Accept.belongs 65536 65536)
    (reject : Deduction Accept.branch Accept.certificate (2^254) (2^254-4)) :
    Deduction start goal (2^256) (2^256-253) := by
  rw [construction,Line.read_imp] at producer
  exact (producer.mp (Accept.viaCertificate step reject)).enlarge (by decide) (by decide)

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
