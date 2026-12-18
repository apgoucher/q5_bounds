import Q5Bounds.Q5.Lower.UniformCost
import Q5Bounds.Q5.Lower.UniformOrderFit

/-! # A finite list for internal codes and assignments

The satisfaction code, the assignment and even its length are objects
of the ground structure. No quantifier over external formulas occurs
in the transfer of the two signed forcing tests. -/
namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0

structure NameTests where
  carrier : HF.Formula 2
  sequences : HF.Formula 2
  domain : HF.Formula 2
  check : HF.Formula 3
  positive : HF.Formula 4
  negative : HF.Formula 4

namespace NameTests
variable (S : NameTests)

def additional : List Clause :=
  [.reflect S.carrier,.move S.carrier,.reflect S.sequences,.move S.sequences,
   .move (.mem 0 1 : HF.Formula 2),.move S.domain,.move S.check,.move S.positive,.move S.negative]

def clauses := Orders.clauses ++ S.additional

def peak := max (max (depth S.carrier) (depth S.sequences))
  (max (max (depth S.domain) (depth S.check)) (max (depth S.positive) (depth S.negative)))

theorem count : S.clauses.length = 15 := rfl

theorem cost : ∀ c ∈ S.clauses, c.complexity ≤ max 430 S.peak ∧ c.arity ≤ 4 := by
  intro c h
  rcases List.mem_append.mp h with h | h
  · have hc := Orders.clause_bounds c h
    exact ⟨hc.1.trans (Nat.le_max_left _ _),hc.2.trans (by decide)⟩
  simp only [additional,List.mem_cons,List.not_mem_nil] at h
  unfold peak
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  all_goals try contradiction
  all_goals simp only [Clause.arity,Clause.complexity,depth]
  all_goals omega

theorem fit {L : Nat} (room : 430 ≤ L) (h : S.peak ≤ L) : Fixed.Fits S.clauses L :=
  ⟨by rw [S.count]; omega, fun c e =>
    ⟨(S.cost c e).1.trans (max_le room h),(S.cost c e).2.trans (by omega)⟩⟩

end NameTests
end Q5Bounds.Q5.Lower.GraphKit
