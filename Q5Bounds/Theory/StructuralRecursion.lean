import Q5Bounds.Theory.VonNeumannArithmetic

/-!
# Definable structural recursion in a set model

Each partial computation is a set of ordered pairs. For a pair (x,v)
in the computation, two local conditions must hold.

* Every element of v is justified by some value at some member of x.
* Each member of x has a value whose whole contribution belongs to v.

-/

namespace Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (two rename)

namespace StructuralRecursion

/-- Apply a two-variable formula in any larger context. -/
private def test {n} (φ : HF.Formula 2) (x y : Fin n) := rename (two x y) φ

private def goodFormula (φ : HF.Formula 2) {n} (g : Fin n) : HF.Formula n :=
  let first : HF.Formula (n+2) := .all (.imp (.mem 0 1)
    (ex (andF (.mem 0 3) (ex (andF (entry g.succ.succ.succ.succ.succ 1 0)
      (test φ 2 0))))))
  let second : HF.Formula (n+2) := .all (.imp (.mem 0 2)
    (ex (andF (entry g.succ.succ.succ.succ 1 0)
      (.all (.imp (test φ 0 1) (.mem 0 3))))))
  .all (.all (.imp (entry g.succ.succ 1 0) (andF first second)))

/-- A single defining formula for every model of the recursion, with the
input at slot zero and the result at slot one. -/
def template (φ : HF.Formula 2) : HF.Formula 2 :=
  ex (andF (goodFormula φ 0) (entry 0 1 2))

end StructuralRecursion
end Q5Bounds.Theory
