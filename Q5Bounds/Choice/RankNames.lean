import Q5Bounds.Theory.VonNeumannArithmetic

/-! The formula for a hereditary forcing name. -/

namespace Q5Bounds.Choice.SetForcing.RankNames

open LaverWA0 VonNeumannArithmetic

private def hereditary {n} (x C : Fin n) : HF.Formula n :=
  ex (andF (.mem x.succ 0) (.all (.imp (.mem 0 1)
    (.all (.all (.imp (VonNeumannArithmetic.entry 2 1 0)
      (andF (.mem 1 3) (.all (.imp (doubleton 0 0 1) (.mem 0 C.succ.succ.succ.succ.succ))))))))))

end Q5Bounds.Choice.SetForcing.RankNames
