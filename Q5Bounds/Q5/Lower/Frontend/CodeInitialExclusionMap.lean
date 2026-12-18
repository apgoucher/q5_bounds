import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionOpen

/-! # Retaining all witnesses of a failure while extending the context -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (carry)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem LocalFailure.map {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {W κ p t η r x C D T : Fin n} {f : Fin n → Fin m}
    (s : LocalFailure Γ W κ p t η r x C D T) (i : Force.extend f Γ Δ) :
    LocalFailure Δ (f W) (f κ) (f p) (f t) (f η) (f r) (f x) (f C) (f D) (f T) := by
  have a := carry i s.carrier
  have b := carry i s.order
  have c := carry i s.check
  have d := carry i s.failure
  rw [Line.rename_comp,SetArithmetic.two_map] at a b
  rw [Line.rename_comp,SetArithmetic.three_map] at c
  rw [Hierarchy.FirstHead.renameForced] at d
  exact ⟨carry i s.low,a,b,carry i s.rule,carry i s.range,
    carry i s.shorter,carry i s.valid,c,d⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
