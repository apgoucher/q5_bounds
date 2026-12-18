import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderFields

/-! # The seven witnesses shared by all unary tests

The registers are arity, test arity, substitution, left formula, right
formula, parser auxiliary and remainder. The stack is in reverse order.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
open Q5Bounds.Q5.Lower.MatrixEval (P)
open LaverWA0
open Trail.Loaded (loaded)

variable {n : Nat}

def stage := (((((((loaded.push 9).push 10).push 12).push 13).push 21).push 22).push 23)

def pushSeven (f : Fin 10 → Fin n) (c d v x y a r : Fin n) : Fin 17 → Fin n :=
  Fin.cases r (Fin.cases a (Fin.cases y (Fin.cases x
    (Fin.cases v (Fin.cases d (Fin.cases c f))))))

def slots (L Z X l D M i h k u c d v x y a r : Fin n) : Fin 17 → Fin n :=
  pushSeven (pack u k h i M D l L Z X) c d v x y a r

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
end
