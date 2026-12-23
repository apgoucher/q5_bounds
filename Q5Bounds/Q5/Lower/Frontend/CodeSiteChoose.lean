import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCheck
import Q5Bounds.Q5.Lower.Frontend.CodeJointLow
import Q5Bounds.Q5.Lower.Frontend.CodeJointLookup

/-! The initial joint theory retains the input axioms and the projection law. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Search.Reflection Search.Reflection.Operation Search.Reflection.Operation.Forward
open Search.Reflection.Operation.Forward.Joint

abbrev initial (Ω : List (HF.Formula 1)) :=
  withCollection (Operation.base (Joint.full (Joint.augment (Lookup.baseList Ω))))

theorem keptInitial {u : HF.Formula 1} (i : u ∈ Ω) : u ∈ initial Ω := by
  have a : u ∈ Joint.augment (Lookup.baseList Ω) :=
    .tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ i))))
  have k : u ∈ Joint.full (Joint.augment (Lookup.baseList Ω)) :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ (.tail _ a))))))
  exact collectionKept (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ k))))))

private theorem lowTagLaw (Ω : List (HF.Formula 1)) :
    closedAtInput LowTag.law ∈ initial Ω := by
  have k : closedAtInput LowTag.law ∈ Search.Reflection.Operation.Forward.Joint.full
      (Search.Reflection.Operation.Forward.Joint.augment (Lookup.baseList Ω)) :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ List.mem_cons_self)))))
  exact collectionKept (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ k))))))

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
