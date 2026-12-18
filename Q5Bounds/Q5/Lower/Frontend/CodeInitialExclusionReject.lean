import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionTransfer
import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPieces

/-! # The final clash in the larger order

One uses a registered move on the whole denial. The solution obtained
at the later condition need not be the image of a small name.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth)
open SetArithmetic (three)
open Force (Pf pad)
open Measure.Pinned (registered)
open Q5Bounds.Choice (solution)
variable {n d h : Nat} {Γ : List (HF.Formula n)}
  {E C D p r x t C' D' p' r' x' t' v : Fin n}

theorem Pieces.reject (s : Pieces Γ p C D r x t)
    (law : Pf Γ (registered E (.move rejection)) 0)
    (ep : Pf Γ (entry E p p') (2^248)) (ec : Pf Γ (entry E C C') (2^248))
    (ed : Pf Γ (entry E D D') (2^248)) (er : Pf Γ (entry E r r') (2^248))
    (ex : Pf Γ (entry E x x') (2^248)) (et : Pf Γ (entry E t t') (2^248))
    (valid : Pf Γ (.mem v C') h) (edge : Pf Γ (entry D' v p') h)
    (yes : Pf Γ (First.tr v C' D' (three r' x' t') solution) d) :
    Pf Γ .bot (max (max (2^248+200) h) d + 5) := by
  have sz : depth (.imp solution .bot) ≤ 120 := by decide +kernel
  have denied := transfer sz law ep ec ed er ex et (pad s.denied (by decide))
  have clash := First.applyAt (sz.trans (by decide)) denied valid edge yes
  exact pad clash (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
