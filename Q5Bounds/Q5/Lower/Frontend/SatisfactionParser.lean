import Q5Bounds.Q5.Lower.Frontend.SatisfactionDecode
import Q5Bounds.Q5.Lower.Frontend.SatisfactionLogic

noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test
open LaverWA0 VonNeumannArithmetic

def tagged {n} (k : Nat) (a b : Fin n) : HF.Formula n :=
  ex (andF (numeralF 0 k) (pairF 0 b.succ a.succ))

def tagF {n} (k : Nat) (a : Fin n) : HF.Formula n :=
  ex (andF (number 0) (tagged k a.succ 0))

def unaryF (k : Nat) : HF.Formula 3 := tagged k 1 2

def binaryF (k : Nat) : HF.Formula 4 :=
  ex (andF (pairF 3 4 0) (tagged k 2 0))

def decoder : Decoder where
  atomic := orF (tagF 0 1) (orF (tagF 1 1) (orF (tagF 2 1) (tagF 3 1)))
  value := orF (tagF 1 2) (andF (orF (tagF 2 2) (tagF 3 2)) (entry 1 2 3))
  neg := unaryF 4
  and := binaryF 5
  or := binaryF 6
  imp := binaryF 7
  iff := binaryF 8
  all := unaryF 9
  some := unaryF 10

end Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test
end
