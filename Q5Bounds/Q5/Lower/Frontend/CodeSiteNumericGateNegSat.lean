import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateConstantSat

/-! # Satisfaction of an emitted negation

The input program uses label four. Its output formula uses label
seven, implication, whose right operand is the low constant.
-/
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

open Row.Propositional (law)
open GuardRewrite (Bi)
open Source.Forcing.Decoder (four four_map)
variable {c W S A T : Fin n} {R : HF.Formula 5} {e : Nat}

open Row.MP.Witness.Reach.Grow (outputGuard)
open private lowStatus from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateConstantSat

private theorem satArr (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 0)
    (nb : Pf Γ (number b) 0) (np : Pf Γ (number p) 0) (nq : Pf Γ (number q) 0)
    (lab : Pf Γ (numeralF i 7) 0) (outer : Pf Γ (pairF i j b) 0)
    (inner : Pf Γ (pairF p q j) 0) (tx : Pf Γ (numeralF t 0) 0)
    (ty : Pf Γ (numeralF u 0) 0) (right : Pf Γ (pairF t u q) 0) :
    Bi Γ (sat U D b σ) ((sat U D p σ).imp .bot) K (2^233+100) := by
  let P := sat U D p σ
  let R := sat U D q σ
  let B := sat U D b σ
  have l : Pf Γ (law B (P.imp R)) (2^233) :=
    Row.Rejection.Gate.binary (D:=D) 7 (by decide) A G (pad live (by decide)) (pad nb (by decide))
      (pad np (by decide)) (pad nq (by decide)) lab outer inner
  have tag : price (law B (P.imp R)) ≤ K := by
    simp only [B,P,R,law,price,K,depth,depth_and,satDepth];decide
  have law := Bi.ofProofs (l.left tag) (l.right tag)
  have f := lowStatus (D:=D) A G live nq tx ty right
  have ff : Pf ((R.imp .bot)::HF.Formula.bot::Γ) .bot 0 := get (.tail _ List.mem_cons_self)
  have empty : Bi Γ R .bot K (2^233) :=
    Bi.ofProofs f (ff.impI.classical.impI.enlarge (by
      simp only [price,K,R,depth,satDepth];decide) (by decide))
  exact (Gate.chain ((satDepth ..).le.trans (by decide))
    (by simp only [P,R,depth,satDepth];decide)
    (by simp only [P,depth,satDepth];decide) law ((Bi.refl P).imp empty)).pad (by decide)

theorem negStatus (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 0)
    (nb : Pf Γ (number b) 0) (np : Pf Γ (number p) 0)
    (lab : Pf Γ (numeralF i 7) 0) (outer : Pf Γ (pairF i j b) 0)
    (inner : Pf Γ (pairF p q j) 0) (tx : Pf Γ (numeralF t 0) 0)
    (ty : Pf Γ (numeralF u 0) 0) (right : Pf Γ (pairF t u q) 0) :
    Bi Γ (sat U D b σ) ((sat U D p σ).imp .bot) K (2^234) := by
  let e := Force.addContext Γ (number q)
  have a := satArr (D:=D) (A.map e) (G.map e) (extra _ live) (extra _ nb) (extra _ np)
    (get List.mem_cons_self) (extra _ lab) (extra _ outer)
    (extra _ inner) (extra _ tx) (extra _ ty) (extra _ right)
  have nq := (outputGuard right.arithmetic).enlarge (show AddSeed.K ≤ K by decide) le_rfl
  exact Bi.pad ⟨a.forward.inlineProof (nq.enlarge (le_max_left ..) le_rfl),
    a.backward.inlineProof (nq.enlarge (le_max_left ..) le_rfl)⟩ (by decide)

theorem signedChild (v : Bool)
    (neg : Bi Γ (sat U D b σ) ((sat U D p σ).imp .bot) K (2^234))
    (child : Pf Γ (signed (combined Rest.rest) U D x p σ y c) 8200)
    (bit : Pf Γ (numeralF c (truthTag (!v))) 0)
    (status : Pf Γ (Row.Propositional.signed v (sat U D b σ)) 0) :
    Pf Γ (CanHit (combined Rest.rest) 1 x y c) (2^235) := by
  have sm := fit ((signedSize (Prefix.sizeGood.trans (by decide)) U D x p σ y c).trans (by decide))
  cases v with
  | true =>
    have no := neg.use (show Pf Γ (sat U D b σ) 0 from status)
      (by simp only [price,K,depth,satDepth];decide)
    exact pad (ap (ap (child.right sm) no) bit) (by decide)
  | false =>
    have yes := neg.not.use (show Pf Γ ((sat U D b σ).imp .bot) 0 from status)
      (by simp only [GuardRewrite.neg,price,K,depth,satDepth];decide)
    have force : Pf Γ (sat U D p σ) (2^234+17) :=
      yes.classical.enlarge (max_le le_rfl (by simp only [price,K,satDepth];decide)) (by decide)
    exact pad (ap (ap (child.left sm) force) bit) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

