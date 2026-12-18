import Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueInputs

/-! # Uniqueness for arithmetic graphs from the closed index law -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique.Source
open Q5Bounds.Q5.Lower
open GroundMatrix.Terms.Addition (uniqueF)
open AddSeed (Pf)

theorem pureAdd : Pf theory uniqueF 8656 :=
  Iteration.proveAdd Iteration.addNext method

theorem pureMul :
    Pf (uniqueF :: theory) GroundMatrix.Terms.Multiplication.uniqueF 8656 :=
  Iteration.proveMul Iteration.mulNext method

end Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique.Source
end
