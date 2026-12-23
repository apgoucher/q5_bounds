-- Adapted from hzy’s two-superhuge/lean/Two/Pair.lean in hzyhhzy/laver-table-results.
import Q5Bounds.Theory.VonNeumannArithmetic

/-! The second iterate as a formula of the pure language of sets.
The intermediate ordinal is existentially bound, not a new symbol. -/

namespace LaverWA0.VonNeumannArithmetic

def twoStep {n : Nat} (E x y : Fin n) : HF.Formula n :=
  ex (andF (entry E.succ x.succ 0) (entry E.succ 0 y.succ))

end LaverWA0.VonNeumannArithmetic
