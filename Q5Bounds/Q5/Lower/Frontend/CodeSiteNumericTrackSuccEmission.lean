import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSuccSemantics
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitRequests

/-! # Specializing the successor semantic theorem at every emitted row -/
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

theorem succAgreement (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (c : SuccCode Γ x y i o t a b)
    (child : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (lu : Pf Γ (.mem u (s 2)) 0) (step : Pf Γ (successor u v) 0)
    (lt : Pf Γ (.mem τ (s 2)) 0) (nz : Pf Γ (number z) 0)
    (rz : Pf Γ (pairF r z h) 0) (row : Pf Γ (entryF 0 H h y p) 0)
    (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) 0) :
    Pf Γ (agreement (s 2) (s 4) (s 3) p τ z v) (2^237) := by
  let L := agreement (s 2) (s 4) (s 3) p τ z v
  let P := L.imp .bot
  have l : depth L ≤ 500 := by
    simp only [L,agreement,depth_and,satDepth,valueSize,depth]
    decide
  have e := Force.addContext Γ P
  have bad : Pf (P::Γ) .bot (2^236+2^232) := by
    refine pad (Index.Emit.succ (d:=2^236+2^231) (B.basis.map e) (fixed.map e)
      (extra P c.zero) (extra P c.one) (extra P c.two)
      (extra P c.first) (extra P c.second) (extra P c.code)
      (extra P rz) (extra P row) ?_) (by decide)
    intro m Δ g ext η r' z' o' h' p' fields
    have f := Force.comp e ext
    refine pad (withVariable (d:=2^236+20001) (B.map f) paid (carry f lt) (Row.MP.numMap f nz)
      (of_decide_eq_true rfl) ?_) (by decide)
    intro m' Ξ j i₁ Y ly val
    have i₂ := Force.comp f i₁
    have t := carry i₂ tr
    have q := carry i₂ child
    rw [tracksMap] at t
    rw [emissionMap] at q
    have ok := successorLaw (B.map i₂) add (carry i₂ lt) t q (carry i₂ lu)
      (carry i₂ step) ly val (fields.map i₁)
    have no := carry (Force.comp ext i₁) (get (Γ:=P::Γ) (p:=P) (d:=0) List.mem_cons_self)
    unfold P L at no
    rw [rename,agreementMap] at no
    exact ap no ok
  exact bad.impI.classical.enlarge (by simp only [P,K,price,depth];omega) (by decide)

theorem succEmission (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (paid : Row.Rejection.Term.law ∈ Λ)
    (fixed : Least.Fixed Γ Index.Emit.operator R (s 2) (s 2) (s 2) H)
    (c : SuccCode Γ x y i o t a b)
    (child : Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) 0)
    (lu : Pf Γ (.mem u (s 2)) 0) (step : Pf Γ (successor u v) 0) :
    Pf Γ (emission H (s 2) (s 4) (s 3) σ N w y v) (2^237+256) := by
  apply makeEmission
  intro m Δ f e τ r z p h lt _ nz _ _ rz row tr
  have h₀ := carry e child
  rw [emissionMap] at h₀
  exact succAgreement (B.map e) add paid (fixed.map e) (c.map e)
    h₀ (carry e lu) (carry e step) lt nz rz row tr

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
