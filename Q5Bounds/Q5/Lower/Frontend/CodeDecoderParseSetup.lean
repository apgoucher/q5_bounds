import Q5Bounds.Q5.Lower.Frontend.CodePathSeparate
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmeticBaseInput
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderReachOpen
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpair

/-! # Common premises of the parser

The Separation formula for the pair code has depth 153 before closing.
It is an instance of the same scheme used for paths. The ground instance
and the corresponding premise in the inner parser are kept separate. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower LaverWA0
open DecoderArithmetic
variable {Ω : List (HF.Formula 1)}

theorem Background.unpairSeparation (b : Background Ω) :
    Background (closedAtInput Unpair.separation :: Ω) := by
  have small : GraphKit.depth Unpair.predicate ≤ 1000 :=
    (Unpair.hitDepth 0).le.trans (by decide)
  exact b.consClosed (p:=Unpair.separation)
    (PathSeparate.sepAtSetup (n:=4) Unpair.predicate (by decide) small)
    (by decide) (by decide)

namespace DecoderArithmetic

/-- Arithmetic sufficient for the first decoder stage. All five deductions
    concern the model's numbers. No external enumeration is used. -/
theorem parseFromFive {Λ : List (HF.Formula 1)}
    (eqs : Order.Equality Λ)
    (ext : closedAtInput (PureZFCore.sentence .extensionality) ∈ Λ)
    (pair : closedAtInput (PureZFCore.sentence .pairing) ∈ Λ)
    (seed : closedAtInput NumberSetup.seed ∈ Λ)
    (sep : closedAtInput Unpair.separation ∈ Λ)
    (step : AddSeed.Pf Λ (closedAtInput Unpair.nextF) (2^224))
    (laws : ∀ u ∈ Path.arithmetic, D (Prepared.inputs Λ) (closedAtInput u) (2^243)) :
    D (Prepared.inputs Λ) (Prepared.telescope 1 3 Prepared.parsed) Prepared.stageCost := by
  have e : AddSeed.Env Λ := ⟨⟨eqs.refl,eqs.symm,eqs.trans,eqs.mem⟩,ext,pair⟩
  exact Path.parseFromArithmetic laws (Unpair.forParser e seed sep step)
    (originOfLaws eqs ext pair seed)

end DecoderArithmetic
end Q5Bounds.Frontend.SetProof
end
