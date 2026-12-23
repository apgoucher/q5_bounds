import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableGraph
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableTotal
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackOutput
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericJoin

/-! # The numerical variable rule

Choose the result once from the given assignment. Later assignments and
all emissions, at all shifts, accept this same result. No enumeration of
the elements of N outside the served model is required.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open Source.Forcing.Arithmetic.Test (tagged)
open Source.Forcing.Decoder (four)
open SetArithmetic (rename two three)
open GraphKit (depth depth_ex depth_and depth_rename)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term (tripleMap)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Strong (Pf K carry pad get ap extra room fit)
open Least (someIn)
open private Line.rename_number Line.rename_comp Line.rename_num Line.rename_pair Line.rename_plus
  Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Row.MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U T D H σ τ x y i j k z a N h p b w r u v : Fin n}
  {good : HF.Formula 1} {Q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (numeralF pairF)
open Index.Emit (operator)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)}
  {s : Fin 6 → Fin n} {R c t b' : Fin n}

private theorem tagZero (zero : Pf Γ (numeralF z 0) 0) (p : Pf Γ (pairF z j x) 0) :
    Pf Γ (tagged 0 x j) 100 := by
  have a : Fits Γ (tagged 0 x j) 100 := by
    unfold tagged
    apply Fits.some z
    rw [Line.rename_and,Line.rename_num,Line.rename_pair]
    exact ((done zero).and (done p)).pad (by decide)
  exact a ((Row.MP.Tag.tagSize (by decide) ..).trans (by decide))

theorem taggedOutput (B : Tag.Supplied Γ G s Λ)
    (fixed : Least.Fixed Γ operator R (s 2) (s 2) (s 2) H)
    (live : Pf Γ (.mem σ (s 2)) 0)
    (sg : depth good ≤ 1000)
    (valid : Pf Γ (Assigned good (s 4) σ N w a) 0)
    (ni : Pf Γ (number i) 0) (m : Pf Γ (.mem i N) 0)
    (sum : Pf Γ (plus i w j) 0) (tx : Pf Γ (tagged 0 x j) 0) :
    Pf Γ (Least.someIn (s 2) (output good H.succ (s 2).succ (s 4).succ (s 3).succ
      σ.succ N.succ w.succ x.succ 0)) (2^237) := by
  refine pad (sample (d:=2^236+1000) sg valid m
    (by rw [someDepth]; have := outputSize sg H.succ (s 2).succ (s 4).succ (s 3).succ
          σ.succ N.succ w.succ x.succ 0; omega) ?_) (by decide)
  intro o Θ g e u x' y' j' h
  obtain ⟨nu,lu,v,_⟩ := sampleValue (B.ground.map e) sg h
  have t := Row.MP.Tag.mapTag e tx
  have l := carry e sum
  rw [Line.rename_plus] at l
  have a := totalVariable ((context B live).map e) sg (carry e m) v t (pad l (by decide))
  have b := variableEmission (B.map e) (fixed.map e) (carry e live)
    (Row.MP.numMap e ni) (carry e m) l t v
  simp only [Least.someIn, Line.rename_ex, Line.rename_and, rename, outputMap]
  exact pad (makeOutput sg lu nu a b) (by decide)

attribute [local irreducible] combined Rest.rest

theorem variableOutput (B : Tag.Supplied Γ G s Λ)
    (fixed : Least.Fixed Γ operator R (s 2) (s 2) (s 2) H)
    (live : Pf Γ (.mem σ (s 2)) 0)
    (valid : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N w a) 0)
    (ni : Pf Γ (number i) 0) (m : Pf Γ (.mem i N) 0)
    (sum : Pf Γ (plus i w j) 0) (zero : Pf Γ (numeralF z 0) 0) (pr : Pf Γ (pairF z j x) 0) :
    Pf Γ (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ (s 4).succ
      (s 3).succ σ.succ N.succ w.succ x.succ 0)) (2^238) := by
  let P := tagged 0 x j
  have e := Force.addContext Γ P
  have s₀ := combinedSize (Rest.small.trans (by decide))
  have out := taggedOutput (x:=x) (B.map e) (fixed.map e)
    (extra P live) s₀ (extra P valid) (extra P ni) (extra P m) (extra P sum)
    (get List.mem_cons_self)
  exact pad (out.inlineProof (tagZero zero pr)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
