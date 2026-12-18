import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryContainsRows
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryContainsEdge
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortArc

/-! Later refinements preserve comparisons of earlier conditions. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Force (pad ap)
open HeadForcing.Dependent.Transition
variable {n : Nat} {Γ : List (HF.Formula n)} {α : Fin 7 → Fin n}
  {p t η r x C B T C' B' r' x' q : Fin n}

theorem Scope.route (s : Scope Γ α p t η r x C B T C' B' r' x' q) :
    Short.Preserves Γ ⟨C,B,q⟩ ⟨C',B',q⟩ := by
  intro m Δ f i a b va vb ba z vz zb
  have k := s.map i
  have step := k.edgeAt (u:=b) (v:=a) vb va ba
  have tr := k.later.O.trans a b z
  have h := ap (ap tr (k.validLater (u:=a) va)) (k.validLater (u:=b) vb)
  exact pad (ap (ap (ap h vz) zb) step) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
