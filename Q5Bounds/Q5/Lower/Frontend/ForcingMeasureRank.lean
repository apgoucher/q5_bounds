import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureCounted
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureNormal

/-! # Both measure clauses and both reflections from the fixed trace tests -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed
open Q5Bounds.Q5.Lower
open LaverWA0
open GraphKit (depth)

def normalTests : List (HF.Formula 7) := [regression 4 5 6 2, fiber 4 5 6 2]
def rankInputs := counted normalTests

private theorem smallNormal : ∀ v ∈ normalTests, depth v ≤ 512 := by
  intro v i
  rcases List.mem_cons.mp i with rfl | t
  · exact regressionDepth ..
  obtain rfl := List.mem_singleton.mp t
  exact fiberDepth ..

theorem rankInputsDepth : ∀ v ∈ rankInputs, depth v ≤ 512 :=
  countedDepth normalTests smallNormal

theorem rankNormal : Pr rankInputs (Superhuge.normal 3 2) 1024 :=
  (countedHas normalTests).normal (take List.mem_cons_self) (take (.tail _ List.mem_cons_self))

theorem rankAssembly : Pr rankInputs (conclusion 0) 1028 :=
  countedAssembly normalTests rankNormal

end Q5Bounds.Frontend.SetProof.Measure.Seed
end
