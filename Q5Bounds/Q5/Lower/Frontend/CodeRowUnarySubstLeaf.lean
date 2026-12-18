import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLeafExtend
import Q5Bounds.Q5.Lower.Frontend.CodeRowSubstConsIntro

/-! # Lookup and empty substitution-vector clauses of the finite scan

For the zero index start with the empty graph. At a successor, open the
evidence for the previous lookup and adjoin a single new justified pair.
The empty vector admits every live stack as its own witness.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF whyF)
open SetArithmetic (rename)
open Strong (Pf get carry pad fit room ap extra)
open GraphKit (depth depth_and depth_ex depth_rename)
open Recognize (site)
open Row.Rejection (seeded decoderGround lookupBase additional)
open Row.Rejection.Probe.Logic (Paid)
open MP.Witness.Reach (Base)
open private Line.rename_num Line.rename_pair Line.rename_number Line.rename_and Line.rename_ex
  Line.rename_or Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U T N v i a b c p w t s x y z g : Fin n} {f : Fin 17 → Fin n}

open Rejection.Trail (Fits done)
open Rejection.Trail.Native (casesAt)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open Source.Forcing.Decoder (four)
variable {Q : HF.Formula n} {r : Fin n}

open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
open Lookup (envMap insertMap retain newest extendGraph)

theorem first (scope : Force.extend f Rejection.seeded Γ) (paid : Paid Γ additional)
    (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512) (_nc : Pf Γ (number c) 512)
    (tag : Pf Γ (tagged 1 c p) 0) (pr : Pf Γ (pairF a b p) 0) (zero : Pf Γ (empty z) 0) :
    Pf Γ (getF c z a) (2^235) := by
  let E := (lookupBase.map scope).facts.data.basis.env
  have r : Pf Γ (.eq a a) 2 := Order.AtRank.refl (by decide) E.toEqEnv a
  have branch : Pf Γ (path z a z a b) 39 :=
    Fits.left _ ((done zero).and (done r)) ((pathSize z a z a b).trans (by decide))
  have q := whyIntro na nb (binaryIntro tag pr) branch
  exact pad (adjoin E paid.adjoin (emptyHistory a zero) (pad q (by decide))) (by decide)

theorem tail (scope : Force.extend f Rejection.seeded Γ) (paid : Paid Γ additional)
    (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512) (nx : Pf Γ (number x) 512)
    (_nc : Pf Γ (number c) 512) (tag : Pf Γ (tagged 1 c p) 0)
    (pr : Pf Γ (pairF a b p) 0) (succ : Pf Γ (successor x i) 0) (h : Pf Γ (getF b x y) 0) :
    Pf Γ (getF c i y) (2^235) := by
  refine pad (getOpen (d:=40000) h ((getSize c i y).trans (by decide)) ?_) (by decide)
  intro m Δ l e g u w
  have step : Pf Δ (successor (l x) (l i)) 0 := carry e succ
  have h := prevIntro (MP.numMap e nx) step (pad w (by decide))
  have branch : Pf Δ (path g (l y) (l i) (l a) (l b)) 550 :=
    Fits.right _ (done h) ((pathSize g (l y) (l i) (l a) (l b)).trans (by decide))
  have code := binaryIntro (MP.Tag.mapTag e tag) (MP.Tag.mapPair e pr)
  have q := whyIntro (MP.numMap e na) (MP.numMap e nb) code branch
  rw [getMap]
  exact adjoin (lookupBase.map (Force.comp scope e)).facts.data.basis.env
    (paid.map e).adjoin (pad u (by decide)) (pad q (by decide))

private theorem settledNil (U T t : Fin n) (zero : Pf Γ (empty z) 0) :
    Pf Γ (settled U T z z t t) 100 := by
  refine pad (settledIntro (d:=60) ?_) (by decide)
  intro m Δ l e i w _ h _ _
  have z₀ : Pf Δ (empty (l z)) 0 := carry e zero
  have r : Pf Δ ((HF.Formula.mem i (l z)).imp .bot) 2 :=
    (z₀.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  let B := supply (l U) (l T) (l t) (l t) i w
  have sz : depth B ≤ 166 := supplySize (l U) (l T) (l t) (l t) i w
  apply (extra (B.imp .bot) (ap r h)).impI.classical.enlarge _ (by decide)
  simp only [price,Strong.K,depth]
  omega

theorem nil (_scope : Force.extend f Rejection.seeded Γ) (_paid : Paid Γ additional)
    (zero : Pf Γ (empty z) 0) : Pf Γ (valid (f (site 2)) (f (site 4)) z z) (2^235) := by
  refine pad (validIntro (d:=136) ?_) (by decide)
  intro m Δ l e t h
  have v := settledNil (l (f (site 2))) (l (f (site 4))) t
    (z:=l z) (carry e zero)
  apply Fits.some t _ ((assignSize (l (f (site 2))) (l (f (site 4))) (l z) (l z) t).trans (by decide))
  rw [Line.rename_and,settledMap,rename]
  exact (done v).and (done h)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
end
