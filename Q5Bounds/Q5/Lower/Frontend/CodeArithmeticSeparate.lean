import Q5Bounds.Q5.Lower.Frontend.CodePatchFilter
import Q5Bounds.Q5.Lower.Frontend.CodeRankGround

/-! # Closed Separation for the arithmetic graph proofs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower LaverWA0
open Source.Forcing.Realize.Critical.Local.Vacant (closedAtSetup)
open CodeInduction.ForcedFinish
open GroundMatrix.Terms.Addition (Fact)

/-- All four free parameters and the candidate are still formal.
    The proof is shared by the update and uniqueness predicates. -/
theorem RawSeparate.arithmetic {p : HF.Formula 5} (small : GraphKit.depth p ≤ 100) :
    Fact start (RawSeparate.sepF p) 16323 :=
  (closedAtSetup (p:=RawSeparate.sepF p) (RawSeparate.sepSmall small)).enlarge
    (by decide) le_rfl

theorem Patch.separation : Fact start (RawSeparate.sepF Patch.P) 16323 :=
  RawSeparate.arithmetic Patch.small

end Q5Bounds.Frontend.SetProof
end
