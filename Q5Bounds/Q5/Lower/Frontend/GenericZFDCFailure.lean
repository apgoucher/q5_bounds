import Q5Bounds.Choice.Dependent

/-! # The first failure of dependent choice -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open Q5Bounds.Choice (dcFormula seqFormula solution)

def failure : HF.Formula 3 :=
  let total : HF.Formula 3 :=
    .all (.imp (.mem 0 3) (.all (.imp (seqFormula 0 1 3)
      (ex (andF (.mem 0 4) (entry 3 1 0))))))
  andF (.all (.imp (.mem 0 3) (rename (fun _ => 0) dcFormula)))
    (andF (ex (.mem 0 2)) (andF total (.imp solution .bot)))

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical
