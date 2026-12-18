import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateBinaryAnswer
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitConnectives

/-! # Signed answers for the four binary connectives -/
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
variable {r : Fin n}

theorem binary (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (fixed : Least.Fixed Γ Index.Emit.operator A (s 2) (s 2) (s 2) H)
    (law : Pf Γ (Strong.law (test (combined Rest.rest) (term (combined Rest.rest)))
      A S (four H (s 2) (s 4) (s 3))) 0)
    (gate : GateKind)
    (tag : Pf Γ (numeralF t gate.tag) 0) (link : Pf Γ (pairF x y r) 0)
    (pr : Pf Γ (pairF t r a) 0)
    (row : Pf Γ (entryF 1 H z a b) 0) (live : Pf Γ (.mem σ (s 2)) 0)
    (nN : Pf Γ (number N) 0) (nz : Pf Γ (number z) 0)
    (zero : Pf Γ (numeralF z 0) 0)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0) (na : Pf Γ (number a) 0)
    (nw : Pf Γ (number w) 0) (no : Pf Γ (number o) 0)
    (left : Pf Γ (entryF 1 S N z x) 0) (right : Pf Γ (entryF 1 S N z y) 0)
    (assigned : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N z w) 0) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) a b σ w o) (2^238) := by
  let R := (signed (combined Rest.rest) (s 2) (s 3) a b σ w o).imp .bot
  let e := Force.addContext Γ R
  have fail : Pf (R::Γ) .bot (2^237+2^235+2^234+150000) := by
    refine pad (Row.Rejection.Probe.Calc.literalChoice (d:=2^237+2^235+2^234+121000)
      (j:=1) (book.basis.map e) (by decide) ?_) (by decide)
    intro m Δ f j I nI one
    have p := Force.comp e j
    have h := carry p row
    rw [entryMap] at h
    have good : gate.tag ∈ [5,6,7,8] := by cases gate <;> decide
    refine pad (Index.Emit.binary (d:=2^237+2^235+2^234+50077) (book.basis.map p)
      (fixed.map p) gate.tag good (Row.MP.Tag.mapLit p tag) (Row.MP.Tag.mapPair p pr)
      (Row.MP.Tag.mapPair p link) (Row.MP.Tag.mapLit p zero) h ?_) (by decide)
    intro l Θ g v η _ nP nQ r₁ r₂ expr eq
    have u := Force.comp p v
    have B := book.map u
    have branch := binaryStatus (D:=(g ∘ f) (s 3)) B.basis B.ground (carry u live)
      gate expr eq
    have hyp := carry u law
    have l₀ := carry u left
    have r₀ := carry u right
    have asn := carry u assigned
    rw [Strong.renameLaw,four_map] at hyp
    rw [entryMap] at l₀ r₀
    rw [assignedMap] at asn
    have sr := termSize (Prefix.sizeGood.trans (by decide))
    have zero' := Row.MP.Tag.mapLit u zero
    have lAns (c : Fin l) (nc : Pf Θ (number c) 0) := childSigns sr B.ground hyp (carry u nN)
      (carry u nz) zero' (carry u nx) nP (carry u nw) nc l₀ r₁ (carry u live) asn
    have rAns (c : Fin l) (nc : Pf Θ (number c) 0) := childSigns sr B.ground hyp (carry u nN)
      (carry u nz) zero' (carry u ny) nQ (carry u nw) nc r₀ r₂ (carry u live) asn
    have ni : Pf Θ (number (g I)) 0 :=
      (DecoderArithmetic.Values.num v nI).enlarge (by decide) le_rfl
    have one' := Row.MP.Tag.mapLit v (one.enlarge (show AddSeed.K ≤ K by decide) le_rfl)
    have a := binaryAnswered B reg add gate (Row.MP.Tag.mapLit u tag) (Row.MP.Tag.mapPair u link)
      (Row.MP.Tag.mapPair u pr) (carry u na) (carry u nw) (carry u no) zero' one' branch
      (lAns _ ni) (lAns _ (carry u nz)) (rAns _ ni) (rAns _ (carry u nz))
    have deny := carry (Force.comp j v) (get (Γ:=R::Γ) (p:=R) (d:=0) List.mem_cons_self)
    unfold R at deny
    rw [rename,signedMap] at deny
    exact ap deny a
  have sm := signedSize (Prefix.sizeGood.trans (by decide)) (s 2) (s 3) a b σ w o
  apply fail.impI.classical.enlarge _ (by decide)
  simp only [price,K,R,depth];omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end

