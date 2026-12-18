import Q5Bounds.Theory.VonNeumannArithmetic

/-! The dependent-choice formula for a given ordinal length. -/

namespace Q5Bounds.Choice

open LaverWA0 VonNeumannArithmetic

def seqFormula {n} (s d X : Fin n) : HF.Formula n :=
  andF (functional s)
    (andF (.all (.imp (.mem 0 d.succ)
      (ex (andF (.mem 0 X.succ.succ) (entry s.succ.succ 1 0)))))
      (.all (.imp (.mem 0 s.succ) (ex (ex
        (andF (.mem 1 d.succ.succ.succ)
          (andF (.mem 0 X.succ.succ.succ) (ordered 1 0 2))))))))

private def total : HF.Formula 3 :=
  .all (.imp (.mem 0 3) (.all (.imp (seqFormula 0 1 3)
    (ex (andF (.mem 0 4) (entry 3 1 0))))))

def solution : HF.Formula 3 :=
  -- After binding f, d, s and y the slots are [y, s, d, f, r, X, κ].
  let extendsF : HF.Formula 7 := .all (.imp (.mem 0 3)
    (.all (.imp (entry 3 1 0) (entry 5 1 0))))
  ex (andF (seqFormula 0 3 2) (.all (.imp (.mem 0 4) (ex (ex
    (andF (seqFormula 1 2 5) (andF extendsF (andF (entry 3 2 0) (entry 4 1 0)))))))))

def dcFormula : HF.Formula 1 :=
  .all (.all (.imp (ex (.mem 0 2)) (.imp total solution)))

end Q5Bounds.Choice
