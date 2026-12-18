import Q5Bounds.Q5.Lower.UniformInput

/-! Disjunction preserves soundness of rejection tests. -/

namespace Q5Bounds.Q5.Lower.MatrixEval

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)

variable {T : Theory lang}

theorem Rejector.either {p q : P} (left : Rejector T p) (right : Rejector T q) :
    Rejector T (.either p q) := by
  intro a ha D n L bad
  exact Or.elim bad (left ha D n L) (right ha D n L)

end Q5Bounds.Q5.Lower.MatrixEval
