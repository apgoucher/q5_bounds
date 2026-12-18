import Q5Bounds.Q5.Lower.UniformOrders
namespace Q5Bounds.Q5.Lower.GraphKit.Orders
open LaverWA0 VonNeumannArithmetic

private theorem bounds (A B : HF.Formula 2) (C D : HF.Formula 3)
    (a : depth A ≤ 420) (b : depth B ≤ 420) (c : depth C ≤ 430) (d : depth D ≤ 430) :
    ∀ t ∈ [Clause.reflect (setF A), Clause.move (setF A), Clause.reflect (setF B),
      Clause.move (setF B), Clause.move C, Clause.move D],
      t.complexity ≤ 430 ∧ t.arity ≤ 3 := by
  simp only [List.forall_mem_cons,Clause.complexity,Clause.arity]
  exact ⟨⟨dep_set A a,by decide⟩,⟨dep_set A a,by decide⟩,⟨dep_set B b,by decide⟩,
    ⟨dep_set B b,by decide⟩,⟨c,by decide⟩,⟨d,by decide⟩,fun _ e => nomatch e⟩

theorem clause_bounds : ∀ t ∈ clauses, t.complexity ≤ 430 ∧ t.arity ≤ 3 := by
  have en : depth (entry 0 1 2 : HF.Formula 3) ≤ 430 := by decide +kernel
  exact bounds carrierF edgeF (cutF 0 1 2) (entry 0 1 2)
    ((dep_relation (1 : Fin 2) 0 0).trans (show 380 ≤ 420 by decide)) dep_edge
    ((dep_cut (0 : Fin 3) 1 2).trans (show 70 ≤ 430 by decide)) en

theorem fit {L : Nat} (enough : 430 ≤ L) : Fixed.Fits clauses L :=
  ⟨by rw [clauses_length]; omega,fun c h => ⟨(clause_bounds c h).1.trans enough,
    (clause_bounds c h).2.trans (by omega)⟩⟩

end Q5Bounds.Q5.Lower.GraphKit.Orders
