import Q5Bounds.Theory.VonNeumannArithmetic

/-! Basic operations on the relations coded by the graph. -/

namespace Q5Bounds.DoughertyJech.Embeddings.Relations

open LaverWA0 VonNeumannArithmetic

/-- All the operations are binary, with unused arguments ignored. -/
inductive Basic
  | bot | imp | eq | mem | all | first | lift | const

/-- The slots for the operation are the tested point, U, A and B. -/
def formula : Basic → HF.Formula 4
  | .bot => .bot
  | .imp => .imp (.mem 0 2) (.mem 0 3)
  | .eq => ex (andF (entry 3 1 0) (entry 4 1 0))
  | .mem => ex (ex (andF (entry 4 2 1) (andF (entry 5 2 0) (.mem 1 0))))
  | .all => .all (.imp (.mem 0 2) (ex (andF (ordered 1 2 0) (.mem 0 4))))
  | .first => ex (ex (ex (andF (ordered 2 1 0) (ordered 0 2 3))))
  | .lift => ex (ex (ex (ex (andF (ordered 3 2 1)
      (andF (ordered 1 0 4) (entry 6 2 0))))))
  | .const => ex (ordered 0 3 1)

end Q5Bounds.DoughertyJech.Embeddings.Relations
