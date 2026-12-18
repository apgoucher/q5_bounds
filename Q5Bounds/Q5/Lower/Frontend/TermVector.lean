import Q5Bounds.Q5.Lower.Frontend.SatisfactionAtoms
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.Vector
open LaverWA0 VonNeumannArithmetic
open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt
  from Q5Bounds.Q5.Lower.Frontend.SatisfactionAtoms
open Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test (binaryAt)
variable {n : Nat}

def whyF (g s i t : Fin n) : HF.Formula n :=
  ex (ex (andF (number 1) (andF (number 0)
    (andF (binaryAt 1 s.succ.succ 1 0)
      (orF (andF (empty i.succ.succ) (.eq 1 t.succ.succ))
        (ex (andF (number 0) (andF (successor 0 i.succ.succ.succ)
          (entry g.succ.succ.succ 1 0)))))))))

def getF (s i t : Fin n) : HF.Formula n :=
  ex (andF (entry 0 s.succ i.succ)
    (.all (.imp (number 0) (.all (.imp (number 0) (.imp (entry 2 1 0)
      (whyF 2 1 0 t.succ.succ.succ)))))))

end Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.Vector
end
