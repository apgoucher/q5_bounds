import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderEmit
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderRead

/-! # Completing both binder rows from the two signed branches -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad ap carry)
open SetArithmetic (rename three)
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Trail (Stage Fits Small)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open MatrixEval (E P Op)
open DecoderArithmetic.Values (num)
open Prepared.Tag.Scheme (labelAt pairAt litTree)
open private Line.rename_ex Line.rename_and Line.rename_plus Line.rename_prod
  Line.rename_num Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c a b x y z h r w i j : Fin n}

open GraphKit (depth_ex depth_and)

/-- Use both stack equations at the very addresses obtained when
opening the binder, preserving the two labels for both signed tests. -/
theorem emitOfSigns (emit : EmitSigns) : EmitBinder := by
  intro n m Γ C t f good W L l M v c x y a b z w every B rx ry ra rb nx ny na nb
    nz zero nw one' src
  have s := bindSize every W x y a b z w
  unfold bindResult at src s
  refine Fits.pad (openWitness (d:=2^236+2^231+100) src (s.trans (by decide)) ?_) (by decide)
  intro Γ₁ e₁ H₁
  rw [depth_ex] at s
  refine Fits.pad (openWitness (d:=2^236+2^231+50) H₁ (by omega) ?_) (by decide)
  intro Γ₂ e₂ H₂
  rw [depth_ex] at s
  refine Fits.pad (openWitness (d:=2^236+2^231) H₂ (by omega) ?_) (by decide)
  intro Γ₃ e₃ H₃
  rw [depth_ex,depth_and] at s
  refine Fits.pad (openPair (d:=2^236+2^230+3000) H₃ (by omega) ?_) (by decide)
  intro Γ₄ e₄ ni first H₄
  rw [depth_and] at s
  refine openPair (d:=2^236+2^230) H₄ (by omega) ?_
  intro Γ₅ e₅ nj second H₅
  have e := Force.comp e₁ (Force.comp e₂ (Force.comp e₃ (Force.comp e₄ e₅)))
  let g := fun i : Fin n => i.succ.succ.succ
  have moved := DecoderArithmetic.Values.carry e₅ first
  rw [Line.rename_pair] at moved
  exact Quantifier.finish emit every (B.map e) (rx.map g) (ry.map g) (ra.map g) (rb.map g)
    (num e nx) (num e ny) (num e na) (num e nb)
    (num e nz) (Index.liftNum e zero) (num e nw) (Index.liftNum e one')
    (num e₅ ni) moved nj second H₅

theorem checksOfSigns (emit : EmitSigns) : CoreChecks (combined rest) :=
  coreChecks (emitOfSigns emit)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
