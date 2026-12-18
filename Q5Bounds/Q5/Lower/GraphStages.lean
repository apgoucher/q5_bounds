import Q5Bounds.Q5.Lower.GraphCertificate
import Q5Bounds.Q5.Lower.GraphGaps
import Q5Bounds.Q5.Lower.GraphSize
import Q5Bounds.Q5.Lower.GraphStage

namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0

def stageTests := gapTests stage ++ (initialTests ++ certificateTests)

theorem stageTests_size : size stageTests ≤ 5000 := by
  have a : depth stageCase ≤ 500 := by decide +kernel
  have b : depth stage ≤ 510 := by
    have h : depth (Q5Bounds.Theory.ordinalFormula 0 : HF.Formula 1) ≤ 10 := by decide
    have h' : depth (.all (.imp (.mem 0 1) between) : HF.Formula 1) ≤ 10 := by decide
    rw [stage,depth_and,depth_and,show depth (.all stageCase) = depth stageCase + 1 from rfl]
    omega
  have c := initialTests_bound
  have h := size_append initialTests certificateTests
  rw [show initialTests.length = 4 from rfl] at h
  have small := certificateTests_size
  exact (gapTests_append stage _).trans (by omega)

end Q5Bounds.Q5.Lower.GraphKit
