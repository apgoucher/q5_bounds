import Q5Bounds.Theory.Ordinals

/-! # Closure under elements and ordered pairs -/

namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Theory (transitiveFormula)

def closedF {n : Nat} (u : Fin n) : HF.Formula n :=
  andF (transitiveFormula u) (.all (.all (.all
    (.imp (.mem 2 u.succ.succ.succ) (.imp (.mem 1 u.succ.succ.succ)
      (.imp (ordered 2 1 0) (.mem 0 u.succ.succ.succ)))))))

end Q5Bounds.Q5.Lower.GraphKit
