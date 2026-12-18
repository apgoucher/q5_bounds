import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackIssue

/-! # Packaging the chosen common numerical result -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term (tripleMap)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize)
open Row.MP (sat satMap)
open private Line.rename_number Line.rename_num Line.rename_pair Line.rename_plus
  Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d k j : Nat} {Γ : List (HF.Formula n)} {ρ : Fin k → Fin n}
   {U T D H σ τ x y i z a N h p b w r u v : Fin n} {good : HF.Formula 1}

namespace Truth
open Least (someIn)

open Strong (Pf pad)
open Row.Rejection.Trail (Fits done)
variable {e b₁ b₂ : Nat}

theorem makeOutput (sg : depth good ≤ 1000)
    (live : Pf Γ (.mem u U) d) (num : Pf Γ (number u) e)
    (allStacks : Pf Γ (total good U T σ N w x u) b₁)
    (allTerms : Pf Γ (emission H U T D σ N w x u) b₂) :
    Pf Γ (someIn U (output good H.succ U.succ T.succ D.succ σ.succ N.succ w.succ x.succ 0))
      (max d (max e (max b₁ b₂))+100) := by
  have fit : Fits Γ (someIn U
      (output good H.succ U.succ T.succ D.succ σ.succ N.succ w.succ x.succ 0))
      (max d (max e (max b₁ b₂))+100) := by
    unfold someIn
    refine Fits.pad (Fits.some (d:=max d (max e (max b₁ b₂+24)+24)+24) u ?_) (by omega)
    rw [Line.rename_and,rename,outputMap]
    exact (done live).and ((done num).and ((done allStacks).and (done allTerms)))
  apply fit
  rw [someDepth]
  exact (Nat.add_le_add_right (outputSize sg ..) 6).trans (by decide)

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
