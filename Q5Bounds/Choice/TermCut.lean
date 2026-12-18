import Q5Bounds.Theory.VonNeumannArithmetic

/-! The union formula for two conditions. -/

namespace Q5Bounds.Choice.SetForcing.Term

open LaverWA0 VonNeumannArithmetic

def unionF {n} (p q u : Fin n) : HF.Formula n :=
  let a : HF.Formula (n+1) := .mem 0 u.succ
  let b := orF (.mem 0 p.succ) (.mem 0 q.succ)
  .all (andF (.imp a b) (.imp b a))

end Q5Bounds.Choice.SetForcing.Term
