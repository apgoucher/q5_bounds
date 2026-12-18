import Q5Bounds.Q5.Lower.Frontend.SatisfactionPolynomial

noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test
open LaverWA0 VonNeumannArithmetic

def numeralF {n : Nat} (x : Fin n) : Nat → HF.Formula n
  | 0 => empty x
  | k+1 => ex (andF (numeralF 0 k) (successor 0 x.succ))
termination_by k => k

/-- These are pairs of internal numbers. The graph used for assignments
separately employs ordinary ordered sets. -/
def pairF {n : Nat} (x y z : Fin n) : HF.Formula n :=
  orF (andF (.mem x y)
      (ex (andF (prodF y.succ y.succ 0) (plus 0 x.succ z.succ))))
    (andF (.imp (.mem x y) .bot)
      (ex (ex (andF (prodF x.succ.succ x.succ.succ 1)
        (andF (plus 1 x.succ.succ 0) (plus 0 y.succ.succ z.succ.succ))))))

end Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test
end
