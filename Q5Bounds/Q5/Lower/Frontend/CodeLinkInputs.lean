import Q5Bounds.Q5.Lower.Frontend.CodeSearchSite
import Q5Bounds.Q5.Lower.Frontend.CodeSearchMatrix
import Q5Bounds.Q5.Lower.Frontend.CodeLinkDataAt

/-! # The shared order laws in the open induction step

The graph provides one order at the root. The two condition binders
and three name binders leave the carrier and relation unchanged. -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Line (read)
open Line.Ground (assumeAt down orderAt beforeF invariantF premise)
open SetArithmetic (two two_map)

def extra := (read Leaf.transF (two (η 1) (η 2))).conj data
def links := linked extra

private theorem transDepth : GraphKit.depth Leaf.transF ≤ 256 := by
  unfold Leaf.transF
  simp only [GraphKit.depth]
  decide +kernel
end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
