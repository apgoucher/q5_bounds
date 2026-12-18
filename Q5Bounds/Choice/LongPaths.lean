import Q5Bounds.Choice.Dependent

/-! The path formula for dependent choice with an enumeration. -/

namespace Q5Bounds.Choice.SetForcing

open LaverWA0 VonNeumannArithmetic

namespace Paths

private def availableF {n} (X r f s l : Fin n) : HF.Formula n :=
  ex (andF (.mem 0 X.succ) (andF (entry r.succ s.succ 0) (entry f.succ l.succ 0)))

private def pickF {n} (X r i f s y : Fin n) : HF.Formula n :=
  andF (.mem y X) (andF (entry r s y) (ex (andF (.mem 0 i.succ)
    (andF (entry f.succ 0 y.succ) (.all (.imp (.mem 0 1)
      (.imp (availableF X.succ.succ r.succ.succ f.succ.succ s.succ.succ 0) .bot)))))))

private def prefixF {n} (s t d : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 d.succ) (.all (.imp (entry s.succ.succ 1 0) (entry t.succ.succ 1 0))))

private def pathF {n} (X r i f s d : Fin n) : HF.Formula n :=
  andF (seqFormula s d X) (.all (.imp (.mem 0 d.succ) (ex (ex
    (andF (seqFormula 1 2 X.succ.succ.succ) (andF (prefixF 1 s.succ.succ.succ 2)
      (andF (entry s.succ.succ.succ 2 0) (pickF X.succ.succ.succ r.succ.succ.succ
        i.succ.succ.succ f.succ.succ.succ 1 0))))))))

end Paths
end Q5Bounds.Choice.SetForcing
