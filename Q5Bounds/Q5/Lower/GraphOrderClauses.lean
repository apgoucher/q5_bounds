import Q5Bounds.Q5.Lower.GraphOrdersSyntax
import Q5Bounds.Q5.Lower.GraphClauses
import Q5Bounds.Q5.Lower.GraphOrdersSize

/-! # The six order tests as clauses on a single stored graph -/
namespace Q5Bounds.Q5.Lower.GraphKit.Orders
open LaverWA0 VonNeumannArithmetic

/-- Reflect and transfer each of the two order components. Transfer the
restriction operation and the predicate for an entry of the order. -/
def clauses : List Clause :=
  [.reflect (setF carrierF), .move (setF carrierF),
   .reflect (setF edgeF), .move (setF edgeF),
   .move (cutF 0 1 2 : HF.Formula 3), .move (entry 0 1 2 : HF.Formula 3)]

theorem clauses_length : clauses.length = 6 := rfl

theorem tests_eq : tests = Clause.tests clauses ++ gapsTests := rfl

theorem tests_mem (t : Test) :
    t ∈ tests ↔ t ∈ gapsTests ++ Clause.tests clauses := by
  rw [tests_eq,List.mem_append,List.mem_append,or_comm]

end Q5Bounds.Q5.Lower.GraphKit.Orders
