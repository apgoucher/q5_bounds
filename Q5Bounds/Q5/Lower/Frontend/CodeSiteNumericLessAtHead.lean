import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessRebase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericQuantMeaningSign
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericArithmeticHit
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessHead
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSep

set_option pp.maxSteps 460
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open private Line.rename_plus Line.rename_number Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W N H D A R U T p b c σ τ τ' h j' r' z' u' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Row.MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Least.liveNum from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastGuardDrop
open private withTrackAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableTracked
variable {w' N' σ' i' : Fin n}
/-! # Turning guarded equality of an addition into strict arithmetic order

The forward direction reads the actual existential witness. The converse
opens the numerical gap and reuses its sum with the right endpoint itself.
The test is needed only at numerical heads and their actual successor. -/
open Row.Propositional (law)
section
open DecoderArithmetic
open HistoryAgreement.Graph (Ground)
namespace Rebase
open private Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

abbrev Checks (Γ : List (HF.Formula n)) (U D σ p u v : Fin n) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ i j w τ, Pf Δ (number i) 0 → Pf Δ (number j) 0 → Pf Δ (number w) 0 →
    Pf Δ (successor i j) 0 → Pf Δ (plus (f u) j w) 0 →
    Pf Δ (.mem i (f U)) 0 → Pf Δ (ordered i (f σ) τ) 0 → Pf Δ (.mem τ (f U)) 0 →
    Bi Δ (sat (f U) (f D) (f p) τ) (.eq w (f v)) K (2^238)

theorem Checks.map (h : Checks Γ U D σ p u v) (a : Force.extend g Γ Δ) :
    Checks Δ (g U) (g D) (g σ) (g p) (g u) (g v) :=
  fun j => h (Force.comp a j)

theorem atHead (B : Ground Γ U) (live : Pf Γ (.mem σ U) 0)
    (ni : Pf Γ (number i) 0) (nj : Pf Γ (number j) 0) (nw : Pf Γ (number w) 0)
    (suc : Pf Γ (successor i j) 0) (sum : Pf Γ (plus u j w) 0)
    (hi : Pf Γ (.mem i U) 0) (h : Checks Γ U D σ p u v) :
    Bi Γ (onHead U D p σ i) (.eq w v) K (2^238+300) := by
  have sa := onHeadSize U D p σ i
  refine (Tag.toBi (d:=2^238+240) ?_ (sa.trans (by decide)) (by rw [depth]; decide)).pad (by decide)
  refine pad (Tag.Scheme.withLivePair (Q:=law (onHead U D p σ i) (.eq w v)) (d:=2^238+40) B hi live (by
    simp only [law,depth_and,depth]; omega) ?_) (by decide)
  intro l Θ f e τ fresh ord
  have b := carry e sum
  rw [Line.rename_plus] at b
  have t := h e (f i) (f j) (f w) τ (Row.MP.numMap e ni) (Row.MP.numMap e nj)
    (Row.MP.numMap e nw) (carry e suc) b (carry e hi) ord fresh
  have a := onHeadSize (f U) (f D) (f p) (f σ) (f i)
  have r := Tag.bridge (satOnHead (D:=f D) (p:=f p) (B.map e) ord).symm t (a.trans (by decide))
    (by rw [satDepth];decide) (by rw [depth];decide)
  rw [show rename f (law (onHead U D p σ i) (.eq w v)) =
      law (onHead (f U) (f D) (f p) (f σ) (f i)) (.eq (f w) (f v)) by
    simp only [law,Line.rename_and,rename,onHeadMap]]
  exact pad (Tag.fromBi r (a.trans (by decide)) (by rw [depth];decide)) (by decide)

end Rebase
end

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
