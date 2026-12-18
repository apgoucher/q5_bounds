import Q5Bounds.Theory.VonNeumannArithmetic

/-! Rows of a finite assignment, encoded by nested pairs. -/

namespace Q5Bounds.Choice

open LaverWA0 VonNeumannArithmetic

namespace SetForcing.Term

def rowF {n} (w σ i y a : Fin n) : HF.Formula n :=
  ex (ex (andF (ordered σ.succ.succ i.succ.succ 1)
    (andF (ordered y.succ.succ a.succ.succ 0) (ordered 1 0 w.succ.succ))))

def hasF {n} (p σ i y a : Fin n) : HF.Formula n :=
  ex (andF (.mem 0 p.succ) (rowF 0 σ.succ i.succ y.succ a.succ))

end SetForcing.Term
end Q5Bounds.Choice
