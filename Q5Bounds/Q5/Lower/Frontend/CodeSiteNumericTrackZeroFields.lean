import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackZeroLive
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackZeroEmpty
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackZeroRead

/-! # A decoded zero formula asserts that the target variable is empty -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open private Line.rename_number Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Source.Forcing.Arithmetic.Test (tagged)
open GuardRewrite (Bi)
open Row.MP.Tag (mapPair mapTag mapLit)
open Row.Rejection.Term (tripleMap)
open Least (someIn)
variable {τ T h c l r R Y Z E : Fin n}
variable {ta body ti j₀ mem bot i₀ k₀ z₀ z' j₁ bt bv : Fin n}

theorem zeroFields (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (nz : Pf Γ (number z) 0) (np : Pf Γ (number p) 0)
    (zero : Pf Γ (numeralF u 0) 0)
    (fields : Index.Emit.ZeroFields Γ z p ta body ti j₀ mem bot i₀ k₀ z₀ z' j₁ bt bv) :
    Pf Γ (agreement (s 2) (s 4) (s 3) p τ z u) (2^236+2^232) := by
  have sm : depth (agreement (s 2) (s 4) (s 3) p τ z u) ≤ 2000 := by
    simp only [agreement,depth_and,satDepth,valueSize,depth]
    decide
  refine pad (withVariable (d:=2^236+30) B paid live nz sm ?_) (by decide)
  intro m Δ f e y ly v
  have first := readZero (B.map e) add (carry e live) (Row.MP.numMap e nz)
    (Row.MP.numMap e np) (fields.map e) v
  have second := emptyValue (B.map e) (carry e live) ly (mapLit e zero) v
  have r := Tag.bridge first second (by rw [satDepth]; decide) (of_decide_eq_true rfl)
    (by rw [valueSize]; decide)
  rw [agreementMap]
  exact Tag.fromBi r (by rw [satDepth]; decide) (by rw [valueSize]; decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
