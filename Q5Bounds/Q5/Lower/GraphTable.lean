import Q5Bounds.Choice.InternalForcing
import Q5Bounds.Q5.Lower.Superhuge

/-! # Sets coding the atomic forcing relations

A table is a set of triples ((p,x),y). Restrict the arguments to
conditions in C and names in N. Only the defining sentence of a table
has to be moved by the finite graph.
-/
namespace Q5Bounds.Q5.Lower.GraphKit.Table
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open Q5Bounds.Choice.SetForcing.Atomic (five)

variable {n : Nat}

def hasF (t p x y : Fin n) : HF.Formula n :=
  ex (andF (ordered p.succ x.succ 0) (entry t.succ 0 y.succ))

def specF (φ : HF.Formula 5) : HF.Formula 4 :=
  -- Start with t, C, D, N. Introduce p, x, y.
  .all (.imp (.mem 0 2) (.all (.imp (.mem 0 5) (.all (.imp (.mem 0 6)
    (Superhuge.both (hasF 3 2 1 0) (rename (five 2 1 0 4 5) φ)))))))

private def testF (φ : HF.Formula 5) : HF.Formula 3 :=
  -- first slots are w,C,D. Seek p,x,y,u with u=(p,x), w=(u,y).
  ex (ex (ex (ex (andF (ordered 3 2 0)
    (andF (ordered 0 1 4) (rename (five 3 2 1 5 6) φ))))))

end Q5Bounds.Q5.Lower.GraphKit.Table
