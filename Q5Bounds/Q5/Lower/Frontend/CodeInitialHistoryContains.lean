import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryContainsRows
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryPush
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryTransfer

/-! The membership test moves each active old child into the new range. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Force (pad comp)

theorem inclusion : Inclusion transportTests := by
  intro n Γ α paid p t η r x C B T C' B' r' x' q Y s name
  refine name.contains s.early.A s.later ?_ q
  intro m Δ f i u a b vu ab ax
  have k := s.map i
  have g := k.transport (comp paid i)
  refine ⟨pad (k.validLater vu) (by decide),?_⟩
  exact pad (g.mem vu (pad ab (by decide)) (pad k.images.range (by decide)) ax) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
