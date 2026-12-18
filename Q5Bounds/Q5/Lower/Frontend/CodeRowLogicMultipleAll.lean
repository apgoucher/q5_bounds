import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultipleBuild
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialNext

/-! # Product induction with the actual successor construction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Div divIntro divSizeSmall rewriteMul)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry bind)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {M l i j x y z a b s u v : Fin n}

open HistoryAgreement.Graph (Ground)
variable {U H r : Fin n}

private theorem nextProduct : NextProduct := by
  intro n Γ l M H r j A nl nm nr nj s h p
  exact product.next A nl nm nr nj s h p

theorem checkedInduction (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n (RawSeparate.sepF productTest) ∈ Γ)
    (nl : Pf Γ (number l) 512) (nm : Pf Γ (number M) 512)
    (h : Pf Γ (Common l M) 0) (p : Pf Γ (.mem x M) 0)
    (H r : Fin n) (nr : Strong.Pf Γ (number r) 512) :
    Strong.Pf Γ (product l M H r) (2^232+2^229+2000000) :=
  checkedInductionOf nextProduct A G paid nl nm h p H r nr

theorem build (A : Base Γ) (G : Ground Γ U)
    (pay₁ : Order.closed n (RawSeparate.sepF multipleTest) ∈ Γ)
    (pay₂ : Order.closed n (RawSeparate.sepF productTest) ∈ Γ)
    (nl : Pf Γ (number l) 512) (H : Fin n) (sq : depth q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ M v, Pf Δ (number M) 0 → Pf Δ (number v) 0 →
        Pf Δ (Stage (f l) M (f H) (f l) v) 0 → Strong.Pf Δ (rename f q) d) :
    Strong.Pf Γ q (max d (2^232+2^230)+10000) :=
  buildOf nextProduct A G pay₁ pay₂ nl H sq body

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
