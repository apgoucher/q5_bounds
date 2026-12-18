import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateNeg
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateNegSat
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitConnectives
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrack

/-! # Signed answers for negation -/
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

open private Row.Rejection.Probe.Calc.literalChoice
  from Q5Bounds.Q5.Lower.Frontend.CodeRowTableTreeEval

theorem bySign (go : ∀ (v : Bool) {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
    Pf Δ (Row.Propositional.signed v (sat U D b σ)) 0 →
    Pf Δ (numeralF o (truthTag v)) 0 →
    Pf Δ (CanHit (combined Rest.rest) 1 a y o) d) :
    Pf Γ (signed (combined Rest.rest) U D a b σ y o) (d+28) := by
  have step (v : Bool) : Fits Γ
      ((Row.Propositional.signed v (sat U D b σ)).imp
        ((numeralF o (truthTag v)).imp (CanHit (combined Rest.rest) 1 a y o))) (d+4) := by
    apply Fits.imp
    apply Fits.imp
    apply done
    exact go v (Force.comp (Force.addContext Γ _) (Force.addContext _ _))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad ((step true).and (step false)
    ((signedSize (Prefix.sizeGood.trans (by decide)) ..).trans (by decide))) (by omega)

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

private theorem negAnswered (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ)
    (tag : Pf Γ (numeralF t 4) 0) (pr : Pf Γ (pairF t x a) 0)
    (na : Pf Γ (number a) 0) (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (zero : Pf Γ (numeralF z 0) 0) (one : Pf Γ (numeralF i 1) 0)
    (neg : Bi Γ (sat U D b σ) ((sat U D p σ).imp .bot) K (2^234))
    (yes : Pf Γ (signed (combined Rest.rest) U D x p σ y i) 8200)
    (deny : Pf Γ (signed (combined Rest.rest) U D x p σ y z) 8200) :
    Pf Γ (signed (combined Rest.rest) U D a b σ y o) (2^235+2^237+141028) := by
  refine bySign (d:=2^235+2^237+141000) ?_
  intro v Δ e sign bit
  have w : ∀ t ∈ Γ, t ∈ Δ := by
    intro t h
    have q := e t h
    rw [renameId] at q
    exact q
  have n := neg.weaken w
  cases v with
  | true =>
    have hit := signedChild true n (deny.weaken w) (zero.weaken w) sign
    exact negHit (book.map e) reg add true (tag.weaken w) (pr.weaken w)
      (na.weaken w) (ny.weaken w) (no.weaken w) (one.weaken w) bit (zero.weaken w) hit
  | false =>
    have hit := signedChild false n (yes.weaken w) (one.weaken w) sign
    exact negHit (book.map e) reg add false (tag.weaken w) (pr.weaken w)
      (na.weaken w) (ny.weaken w) (no.weaken w) (one.weaken w) bit (one.weaken w) hit

theorem negation (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (fixed : Least.Fixed Γ Index.Emit.operator A (s 2) (s 2) (s 2) H)
    (law : Pf Γ (Strong.law (test (combined Rest.rest) (term (combined Rest.rest)))
      A S (four H (s 2) (s 4) (s 3))) 0)
    (tag : Pf Γ (numeralF t 4) 0) (pr : Pf Γ (pairF t x a) 0)
    (row : Pf Γ (entryF 1 H z a b) 0) (live : Pf Γ (.mem σ (s 2)) 0)
    (nN : Pf Γ (number N) 0) (nz : Pf Γ (number z) 0)
    (zero : Pf Γ (numeralF z 0) 0)
    (nx : Pf Γ (number x) 0) (na : Pf Γ (number a) 0) (nb : Pf Γ (number b) 0)
    (ny : Pf Γ (number y) 0) (no : Pf Γ (number o) 0)
    (grammar : Pf Γ (entryF 1 S N z x) 0)
    (assigned : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N z y) 0) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) a b σ y o) (2^238) := by
  let R := (signed (combined Rest.rest) (s 2) (s 3) a b σ y o).imp .bot
  let e := Force.addContext Γ R
  have fail : Pf (R::Γ) .bot (2^235+2^237+230000) := by
    refine pad (Row.Rejection.Probe.Calc.literalChoice (d:=2^235+2^237+212000)
      (j:=1) (book.basis.map e) (by decide) ?_) (by decide)
    intro m Δ f j I nI one
    have p := Force.comp e j
    have h := carry p row
    rw [entryMap] at h
    refine pad (Index.Emit.neg (d:=2^235+2^237+141029) (book.basis.map p)
      (fixed.map p) (Row.MP.Tag.mapLit p tag) (Row.MP.Tag.mapPair p pr)
      (Row.MP.Tag.mapLit p zero) h ?_) (by decide)
    intro l Θ g v _ _ P _ _ _ tag7 outer inner lit r low nP emit
    have u := Force.comp p v
    have B := book.map u
    have branch := negStatus (D:=(g ∘ f) (s 3)) B.basis B.ground (carry u live)
      (carry u nb) nP tag7 outer inner lit r low
    have hyp := carry u law
    have row' := carry u grammar
    have asn := carry u assigned
    rw [Strong.renameLaw,four_map] at hyp
    rw [entryMap] at row'
    rw [assignedMap] at asn
    have sr := termSize (Prefix.sizeGood.trans (by decide))
    have zero' := Row.MP.Tag.mapLit u zero
    have ans (c : Fin l) (nc : Pf Θ (number c) 0) := childSigns sr B.ground hyp (carry u nN) (carry u nz)
      zero' (carry u nx) nP (carry u ny) nc row' emit (carry u live) asn
    have ni : Pf Θ (number (g I)) 0 :=
      (DecoderArithmetic.Values.num v nI).enlarge (by decide) le_rfl
    have one' := Row.MP.Tag.mapLit v (one.enlarge (show AddSeed.K ≤ K by decide) le_rfl)
    have a := negAnswered B reg add (Row.MP.Tag.mapLit u tag) (Row.MP.Tag.mapPair u pr)
      (carry u na) (carry u ny) (carry u no) zero' one' branch
      (ans _ ni)
      (ans _ (carry u nz))
    have deny := carry (Force.comp j v) (get (Γ:=R::Γ) (p:=R) (d:=0) List.mem_cons_self)
    unfold R at deny
    rw [rename,signedMap] at deny
    exact ap deny a
  have sm := signedSize (Prefix.sizeGood.trans (by decide)) (s 2) (s 3) a b σ y o
  apply fail.impI.classical.enlarge _ (by decide)
  simp only [price,K,R,depth];omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

