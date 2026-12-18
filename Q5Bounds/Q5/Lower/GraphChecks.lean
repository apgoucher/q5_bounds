import Q5Bounds.Q5.Lower.GraphHierarchyZF
import Q5Bounds.Q5.Lower.GraphWitness

/-! # A single check-name formula for all stages

An empty tag makes the contribution of a ground member unconditional. -/

noncomputable section
namespace Q5Bounds.Q5.Lower.GraphKit.Checks
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (two rename)

/-- The three slots hold the output, the input and the unused stage. -/
def formula : HF.Formula 3 :=
  rename (two 0 1) (computation (ex (andF (empty 0) (ordered 2 0 1))))

theorem small : depth formula ≤ 430 := by
  rw [formula,depth_rename]
  decide +kernel

end Q5Bounds.Q5.Lower.GraphKit.Checks
