import Q5Bounds.Q5.Lower.Frontend.CodeSearchPeelBase

/-! # The last edge of addition and multiplication

Adding one more index takes the successor of the old sum. Multiplying
at the next index adds the fixed input on the right of the old product.
Both laws reuse the ground graph update at its original rank. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open DecoderArithmetic.Values (Data addSize mulSize successorAt)
open private DecoderArithmetic.Values.stepAdd DecoderArithmetic.Values.stepMul
  from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitTotal
variable {n : Nat} {Γ : List (HF.Formula n)}

theorem peelAdd (s : Data Γ) (h : Order.closed n (RawSeparate.sepF Iteration.P) ∈ Γ) :
    Peel Γ symbols.add Successor.R := by
  apply peelOfStep s h addSize (of_decide_eq_true rfl)
    (Iteration.pureAdd Iteration.addNext) (by decide)
  · intro m Δ v a r nv _
    exact AddSeed.pad (successorAt r nv) (by decide)
  · intro m Δ a i v b t r old index last
    exact AddSeed.pad (DecoderArithmetic.Values.stepAdd r old index last) (by decide)

theorem peelMul (s : Data Γ) (h : Order.closed n (RawSeparate.sepF Iteration.P) ∈ Γ) :
    Peel Γ symbols.mul symbols.add := by
  apply peelOfStep s h mulSize addSize ForcedUnique.productProof (by decide)
  · intro m Δ v a r nv na
    exact AddSeed.pad (r.sum nv na) (by decide)
  · intro m Δ a i v b t r old index last
    exact AddSeed.pad (DecoderArithmetic.Values.stepMul r old index last) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end
