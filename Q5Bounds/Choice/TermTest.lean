import Q5Bounds.Choice.AtomicConstruction
import Q5Bounds.Choice.TermRows

/-! Consistency of two conditions relative to a history. -/

namespace Q5Bounds.Choice.SetForcing.Term

open LaverWA0 VonNeumannArithmetic Certificate

variable {n : Nat}

private def fireF (g p τ r i y : Fin n) : HF.Formula n :=
  ex (andF (hasF p.succ τ.succ i.succ y.succ 0) (tripleF g.succ τ.succ r.succ 0))

def consistentF (g p q τ r : Fin n) : HF.Formula n :=
  let a := fireF g.succ.succ p.succ.succ τ.succ.succ r.succ.succ 1 0
  let b := fireF g.succ.succ q.succ.succ τ.succ.succ r.succ.succ 1 0
  let c := fireF g.succ.succ.succ p.succ.succ.succ τ.succ.succ.succ r.succ.succ.succ 2 0
  .all (.all (andF (.imp a (.all (.imp c (.eq 1 0)))) (.imp b a)))

end Q5Bounds.Choice.SetForcing.Term
