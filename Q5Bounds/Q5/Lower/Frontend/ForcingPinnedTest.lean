import Q5Bounds.Q5.Lower.GraphRank
import Q5Bounds.Theory.VonNeumannArithmetic

/-! # A single ground test for a pinned condition

The five slots hold the two carriers, the target relation, the shift
graph and the proposed condition. The common refinement belongs to
the target carrier, and the shift graph supplies the image condition.
-/
namespace Q5Bounds.Frontend.Source.Forcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic

def pinnedF : HF.Formula 5 :=
  .all (.imp (.mem 0 1) (.all (.imp (.mem 0 3)
    (.imp (entry 4 0 6) (.imp (entry 4 0 1)
      (.all (.imp (entry 6 2 0) (entry 5 1 0))))))))

theorem pinnedDepthExact : GraphKit.depth pinnedF = 32 := by decide

theorem pinnedDepth : GraphKit.depth pinnedF ≤ 128 :=
  pinnedDepthExact.le.trans (by decide)

end Q5Bounds.Frontend.Source.Forcing
