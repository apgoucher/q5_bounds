import Q5Bounds.Theory.VonNeumannArithmetic

/-! An ordinal is a transitive set of transitive sets. -/

namespace Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic

def transitiveFormula {n} (a : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 a.succ) (.all (.imp (.mem 0 1) (.mem 0 a.succ.succ))))

def ordinalFormula {n} (a : Fin n) : HF.Formula n :=
  andF (transitiveFormula a) (.all (.imp (.mem 0 a.succ) (transitiveFormula 0)))

end Q5Bounds.Theory
