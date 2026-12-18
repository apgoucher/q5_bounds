import Q5Bounds.Choice.AtomicConstruction
import Q5Bounds.Q5.Lower.Frontend.SatisfactionParser

noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)

private def binaryAt {n} (k : Nat) (a x y : Fin n) : HF.Formula n :=
  ex (andF (pairF x.succ y.succ 0) (tagged k a.succ 0))

private def membershipAt {n} (a x y : Fin n) : HF.Formula n :=
  ex (ex (andF (numeralF 1 0) (andF (pairF y.succ.succ 1 0)
    (binaryAt 2 a.succ.succ x.succ.succ 0))))

private def atoms : HF.Formula 3 :=
  ex (ex (ex (ex (andF (number 3) (andF (number 2)
    (andF (tripleF 6 3 4 1) (andF (tripleF 6 2 4 0)
      (orF (andF (membershipAt 5 3 2) (.mem 1 0)) (andF (binaryAt 3 5 3 2) (.eq 1 0))))))))))

end Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test
end
