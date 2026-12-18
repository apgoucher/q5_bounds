import Q5Bounds.Choice.AtomicConstruction

/-! Formulas for a history satisfying a specified stage recurrence. -/

namespace Q5Bounds.Choice.SetForcing

open LaverWA0 VonNeumannArithmetic Certificate

namespace StageTest

def historyTemplate
    (F : ∀ {n}, Fin n → Fin n → Fin n → Fin n → HF.Formula n)
    {n} (g α : Fin n) : HF.Formula n :=
  let t := tripleF g.succ.succ.succ 2 1 0
  let u := F g.succ.succ.succ 2 1 0
  .all (.imp (.mem 0 α.succ) (.all (.all (andF (.imp t u) (.imp u t)))))

/-- The formula for a stage comparison can be fixed before choosing the model. -/
def template (F : ∀ {n}, Fin n → Fin n → Fin n → Fin n → HF.Formula n)
    {n} (α x y : Fin n) : HF.Formula n :=
  ex (andF (historyTemplate F 0 α.succ) (F 0 α.succ x.succ y.succ))

end StageTest
end Q5Bounds.Choice.SetForcing
