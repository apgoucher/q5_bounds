import Q5Bounds.Q5.Lower.Frontend.TestRank
import Q5Bounds.Q5.Lower.RecoverVacuity
import Q5Bounds.Q5.Lower.RejectChecks
import Q5Bounds.Q5.Lower.RejectLogic
import Q5Bounds.Q5.Lower.RejectRoot

/-! Rejection tests for unannotated logical axioms. -/

namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)

variable {T : Theory lang}

def unannotated : P := .either badLine badVacuity

theorem unannotated_safe : Safe T unannotated :=
  badLine_safe.either badVacuity_safe

theorem plain_rejector : Rejector T (report unannotated) := rejector unannotated_safe

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath

namespace Q5Bounds.Q5.Lower.MatrixEval.RejectChecks

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)

open Q5Bounds.Frontend.Uniform (testDepth)
open RejectPath

/-- Incorporate the vacuity check into the same path search. -/
def plain : P := .either RejectRoot.badRoot (report unannotated)

theorem plain_safe {T : Theory lang} : Rejector T plain :=
  RejectRoot.safe.either plain_rejector

theorem plain_depth : testDepth plain = 11 := rfl

end Q5Bounds.Q5.Lower.MatrixEval.RejectChecks
