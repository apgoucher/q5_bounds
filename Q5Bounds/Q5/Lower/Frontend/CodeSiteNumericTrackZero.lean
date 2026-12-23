import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackZeroFields
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackZeroTotal
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackZeroData
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackIssue
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitVariables

/-! # Zero agrees with the emitted formula and works on every numerical stack -/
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

open private Least.liveNum from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastGuardDrop
open Index.Emit (operator)
variable {η : Nat → Fin n}

theorem zeroAgreement (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ operator R (s 2) (s 2) (s 2) H)
    (two : Pf Γ (numeralF t 2) 0) (zero : Pf Γ (numeralF u 0) 0)
    (pr : Pf Γ (pairF t u x) 0) (live : Pf Γ (.mem τ (s 2)) 0)
    (nz : Pf Γ (number z) 0) (np : Pf Γ (number p) 0)
    (rz : Pf Γ (pairF r z h) 0) (row : Pf Γ (entryF 0 H h x p) 0) :
    Pf Γ (agreement (s 2) (s 4) (s 3) p τ z u) (2^237-512) := by
  let L := agreement (s 2) (s 4) (s 3) p τ z u
  let P := L.imp .bot
  let J := pairF u u u
  have l : depth L ≤ 500 := by
    simp only [L,agreement,depth_and,satDepth,valueSize,depth]
    decide
  have e := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) J)
  have bad : Pf (J::P::Γ) .bot (2^236+2^235) := by
    refine pad (Index.Emit.zero (d:=2^236+2^232+1) (B.basis.map e) (fixed.map e)
      (extra J (extra P two)) (extra J (extra P zero)) (extra J (extra P pr))
      (get List.mem_cons_self) (extra J (extra P rz)) (extra J (extra P row)) ?_) (by decide)
    intro o Θ g ext ta body ti j mem bot i k z0 z' j1 bt bv fields
    let f := Force.comp e ext
    have eq := zeroFields (B.map f) add paid (carry f live) (Row.MP.numMap f nz)
      (Row.MP.numMap f np) (mapLit f zero) fields
    have no := carry ext (get (Γ:=J::P::Γ) (p:=P) (d:=0) (.tail _ List.mem_cons_self))
    unfold P L at no
    rw [rename,agreementMap] at no
    exact ap no eq
  have k := bad.inlineProof (extra P (Policy.zeroNode B.basis zero))
  exact k.impI.classical.enlarge (by simp only [P,K,price,depth];omega) (by decide)

theorem zeroEmission (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ operator R (s 2) (s 2) (s 2) H)
    (two : Pf Γ (numeralF t 2) 0) (zero : Pf Γ (numeralF u 0) 0)
    (pr : Pf Γ (pairF t u x) 0) :
    Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) (2^237-512+256) := by
  apply makeEmission
  intro o Θ g e τ r z p h lt _ nz np _ rz row _
  exact zeroAgreement (B.map e) add paid (fixed.map e)
    (mapLit e two) (mapLit e zero) (mapPair e pr) lt nz np rz row

theorem zeroOutput (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ operator R (s 2) (s 2) (s 2) H)
    (two : Pf Γ (numeralF t 2) 0) (zero : Pf Γ (numeralF u 0) 0)
    (pr : Pf Γ (pairF t u x) 0) (nx : Pf Γ (number x) 0) (nu : Pf Γ (number u) 0) :
    Pf Γ (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ (s 4).succ
      (s 3).succ σ.succ N.succ w.succ x.succ 0)) (2^237+42000) := by
  exact pad (makeOutput (Prefix.sizeGood.trans (by decide)) (Least.liveNum B.ground nu) nu
    (zeroTotal B reg add two zero pr nx nu)
    (zeroEmission B add paid fixed two zero pr)) (by decide)

theorem zeroEval (B : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ operator R (s 2) (s 2) (s 2) H)
    (v : Index.Eval Γ η (MatrixEval.zero MatrixEval.E) x) :
    Pf Γ (Least.someIn (s 2) (output (combined Rest.rest) H.succ (s 2).succ (s 4).succ
      (s 3).succ σ.succ N.succ w.succ x.succ 0)) (2^238) := by
  obtain ⟨t,u,two,pr,nu,zero⟩ := zeroData B.basis v
  let P := numeralF u 0
  let e := Force.addContext Γ P
  have nx : Pf Γ (number x) 0 := v.numeric.enlarge (by decide) le_rfl
  have out := zeroOutput (σ:=σ) (N:=N) (w:=w) (B.map e) reg add paid (fixed.map e)
    (extra P two) (get List.mem_cons_self) (extra P pr) (extra P nx) (extra P nu)
  exact pad (out.inlineProof zero) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
