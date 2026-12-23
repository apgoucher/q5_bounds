import Q5Bounds.Q5.Lower.Frontend.GenericZFDCCost
import Q5Bounds.Q5.Lower.Frontend.GenericZFDCStage
import Q5Bounds.Q5.Lower.Frontend.RealizeCost
import Q5Bounds.Q5.Lower.GraphOrdersSize

/-! # Installing the finite list of critical forcing tests

The bound is for the entire setup. It is uniform in the proof length
and separate from the cost of deriving the guarded conclusion.
-/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice (solution seqFormula dcFormula)
open Q5Bounds.Q5.Lower GraphKit
open SetArithmetic (three)
open private Q5Bounds.Frontend.Source.Forcing.Realize.Critical.lim
  from Q5Bounds.Q5.Lower.Frontend.GenericZFDCDepth

private theorem appendCost {ts us : List Test} {n k l}
    (a : size ts ≤ n) (b : size us ≤ k) (len : ts.length = l) :
    size (ts ++ us) ≤ max n k + 6*l := by
  rw [← len]
  exact (size_append ts us).trans (Nat.add_le_add_right (max_le_max a b) _)

private theorem consCost {t : Test} {ts : List Test} {n k}
    (a : t.size ≤ n) (b : size ts ≤ k) : size (t :: ts) ≤ max n k + 6 :=
  Nat.add_le_add_right (max_le_max a b) _

private theorem ambientCost {n} {P : HF.Formula n} {b} (h : depth P ≤ b) :
    (ambientTest P).size ≤ 8*b + 12*n + 50 :=
  (ambientTest_bound P).trans
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _) _)

private theorem innerCost : size (Orders.regularTests ++ stageTests) ≤ 5050 := by
  have tail (ts us : List Test) : size us ≤ size (ts ++ us) := by
    induction ts with
    | nil => rw [List.nil_append]
    | cons t ts ih =>
      rw [List.cons_append,size]
      exact (ih.trans (le_max_right _ _)).trans (Nat.le_add_right _ _)
  apply (tail (gapTests Orders.both) _).trans
  rw [← List.append_assoc]
  exact Orders.gap_cost

private theorem boundDepth (P : HF.Formula 1) (h : depth P ≤ 550) :
    depth (boundedStage P) ≤ 559 := by
  simp only [boundedStage,stageAbove,depth,depth_and,depth_rename,depth_ex]
  omega

private theorem gapsCost : size dcGapTests ≤ 5074 := by
  have p : ∀ (P : HF.Formula 1), depth P ≤ 580 → size (gapTests P) ≤ 4804 := by
    intro P h
    exact (gapTests_size P).trans (by omega)
  exact (appendCost (p _ stageDepth)
    (consCost (ambientCost (boundDepth _ goodHeadDepth)) innerCost)
      (show (gapTests dcStage).length = 3 from rfl)).trans (by decide)

theorem liftCost : size liftTests ≤ 5156 := by
  have p : ∀ (P : HF.Formula 2), depth P ≤ 620 → size (witnessTests P) ≤ 5132 := by
    intro P h
    exact (witness_cost P).trans (by omega)
  have witness := appendCost (p _ containerDepth) gapsCost
    (show (witnessTests container).length = 3 from rfl)
  exact (consCost (ambientCost Q5Bounds.Frontend.Source.Forcing.Realize.Critical.lim)
    witness).trans (by decide)

theorem ordersCost : size Orders.tests ≤ 5086 := by
  have bound := Clause.size_tests Orders.clause_bounds
  rw [Orders.clauses_length] at bound
  rw [Orders.tests_eq]
  exact (appendCost bound Orders.gap_cost
    (show (Clause.tests Orders.clauses).length = 6 from rfl)).trans (by decide)

theorem reqCost : size requirements ≤ 5420 := by
  have a := appendCost moveCost ordersCost (show moveTests.length = 6 from rfl)
  exact (appendCost a liftCost
    (show (moveTests ++ Orders.tests).length = 44 from rfl)).trans (by decide)

theorem count : (standard requests).length = 105 := rfl

theorem setupCost : size (standard requests) ≤ 5960 := by
  have bound : ∀ c ∈ tests.clauses, c.complexity ≤ 470 ∧ c.arity ≤ 4 :=
    fun c hc => ⟨(fits.clauses c hc).1,(tests.cost c hc).2⟩
  have clauses := Clause.size_tests bound
  rw [tests.count] at clauses
  have cost := appendCost reqCost clauses (show requirements.length = 81 from rfl)
  have le : ∀ t : List Test, size t ≤ 5906 → size (standard t) ≤ 5960 := by
    intro t h
    exact (standard_bound t).trans (by omega)
  exact le _ (cost.trans (by decide))

theorem install (L : Nat) : FiniteTest.Install (Fixed.setup requests) L := by
  apply GraphKit.install
  have room := Fixed.margin L
  exact (Nat.add_le_add_right setupCost 27).trans (by omega)

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical
