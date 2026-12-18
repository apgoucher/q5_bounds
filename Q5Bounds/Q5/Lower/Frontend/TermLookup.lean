import Q5Bounds.Q5.Lower.Frontend.SatisfactionParser

noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (two rename)

private def nextVar {n} (a b : Fin n) : HF.Formula n :=
  ex (andF (number 0)
    (orF (andF (tagged 1 a.succ 0) (.eq a.succ b.succ))
      (andF (tagged 0 b.succ 0)
        (ex (andF (successor 1 0) (tagged 0 a.succ.succ 0))))))

private def initial {n} (a : Fin n) : HF.Formula n := ex (andF (empty 0) (tagged 0 a.succ 0))

private def reasonF {n} (g x σ a : Fin n) : HF.Formula n :=
  orF (andF (.imp (ex (ex (ordered 1 0 σ.succ.succ))) .bot) (entry σ a x))
    (ex (ex (andF (ordered 1 0 σ.succ.succ)
      (orF (andF (.eq x.succ.succ 1) (rename (fun _ => a.succ.succ) (initial (n := 1) 0)))
        (ex (andF (rename (two a.succ.succ.succ 0) (nextVar 0 1))
          (entry g.succ.succ.succ 1 0)))))))

def lookup : HF.Formula 3 :=
  ex (andF (entry 0 1 2) (.all (.all (.imp (entry 2 1 0) (reasonF 2 5 1 0)))))

end Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms
end
