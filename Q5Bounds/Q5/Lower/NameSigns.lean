import Q5Bounds.Theory.Arithmetic

/-! # The four slots of a signed forcing test -/

namespace Q5Bounds.Q5.Lower.GraphKit.NameTests
open LaverWA0.SetArithmetic (three)

variable {V : Type}

def four (a b c d : V) : Fin 4 → V := Fin.cases a (three b c d)

end Q5Bounds.Q5.Lower.GraphKit.NameTests
