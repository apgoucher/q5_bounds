import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupFreeRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermTransfer

/-! # Free lookup is invariant when pushing a bound head -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf get pad carry fit room ap extra)
open HistoryAgreement.Graph (Ground)
open GuardRewrite.Lookup (raw rawDepth)
open Rejection.Trail (Fits done)
open private Line.rename_and Line.rename_or Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {U g x a b s h t p v l : Fin n} {P Q R : HF.Formula n}
open DecoderLookup (entryDepth orderedDepth)
open Rejection.Trail.Native (casesAt)
open Source.Forcing.Arithmetic.Test (tagged pairF numeralF)
open MP.Tag (openTag mapTag)
open Rejection.Gate (Label)
open MP.Witness.Reach (Base)
open private Line.rename_pair Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.nextVar
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.initial
  from Q5Bounds.Q5.Lower.Frontend.TermLookup
variable {i j : Fin n}

open GuardRewrite (Bi)

private theorem readTail (L : Label Γ U a 1) (z : Pf Γ (tailOut x a t) 0) :
    Pf Γ (raw t a x) (2^226+5048) := by
  let B := andF (next a.succ 0) (raw t.succ 0 x.succ)
  have i := Strong.bind Γ B
  have y : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  have c : price B ≤ Strong.K := fit (by unfold B; lookupSize)
  have eq := nextEqFree (b:=0) (L.map i) (y.left c)
  refine z.exE (q:=raw t a x) (e:=2^226+5000) ?_
    (room (by lookupSize)) (room (by lookupSize))
  rw [rawMap]
  exact rewriteRaw (L.ctx.env.map i) eq (y.right c)

private theorem extract (L : Label Γ U a 1) (r : Pf Γ (response x a h t) 0) :
    Pf Γ (raw t a x) (2^226+6024) := by
  refine casesAt (P:=head x a h) (R:=tailOut x a t) (d:=2^226+6000)
    r (by lookupSize) (room (by lookupSize)) ?_ ?_
  · let D := head x a h
    have k : Pf (D :: Γ) D 0 := get List.mem_cons_self
    have no := notFirst (L.map (Force.addContext Γ D))
      (k.right (fit (by lookupSize)))
    exact (extra ((raw t a x).imp .bot) no).impI.classical.enlarge
      (by simp only [price,Strong.K,rawDepth,depth];decide) (by decide)
  · exact pad (readTail (x:=x) (t:=t) (L.map (Force.addContext Γ (tailOut x a t)))
      (get List.mem_cons_self)) (by decide)

private theorem value (C : MP.Context Γ U) (E : AddSeed.Env Γ)
    (o : Pf Γ (ordered h t s) 24) (tag : Pf Γ (tagged 1 a i) 0)
    (k : Pf Γ (raw s a x) 0) : Pf Γ (raw t a x) (2^227) := by
  refine pad (openTag (p:=raw t a x) (e:=2^226+70000) (by decide) tag (by lookupSize) ?_) (by decide)
  intro m Δ f e y n q
  have L := Label.ofPair (C.map e) (pad n (by decide)) (pad q (by decide)) (by decide)
  have o' := carry e o
  have k' := carry e k
  rw [Order.renameOrdered] at o'
  rw [rawMap] at k'
  have r := inspect (envMap E e) o' k'
  let D := response (f x) (f a) (f h) (f t)
  have b := extract (h:=f h) (t:=f t) (x:=f x) (L.map (Force.addContext Δ D))
    (get List.mem_cons_self)
  rw [rawMap]
  exact pad (b.inlineProof r) (by decide)

private theorem returnTail (E : Order.EqEnv Γ) (nu : Pf Γ (number i) 0)
    (tag : Pf Γ (tagged 1 a i) 0) (k : Pf Γ (raw t a x) 0) (h : Fin n) :
    Pf Γ (response x a h t) 113 := by
  have u : Pf Γ (tailOut x a t) 111 := by
    apply Fits.some a _ (by lookupSize)
    rw [Line.rename_and,nextMap,rawMap]
    exact (done (nextFree E nu tag)).and (done k)
  exact Fits.right _ (done u) (by lookupSize)

private theorem reuseTail (A : Base Γ) (paid : Order.closed n adjoinF ∈ Γ)
    (o : Pf Γ (ordered h t s) 24) (nu : Pf Γ (number i) 0)
    (tag : Pf Γ (tagged 1 a i) 0) (k : Pf Γ (raw t a x) 0) :
    Pf Γ (raw s a x) 90113 := by
  let P := response x a h t
  have u := assemble (x:=x) (a:=a) (A.map (Force.addContext Γ P)) (.tail _ paid)
    (extra P o) (get List.mem_cons_self)
  exact u.inlineProof (returnTail A.eq nu tag k h)

theorem freeTail (A : Base Γ) (G : Ground Γ U) (o : Pf Γ (ordered h t s) 24)
    (paid : Order.closed n adjoinF ∈ Γ) (na : Pf Γ (number i) 0)
    (tag : Pf Γ (tagged 1 a i) 0) : Rejection.Term.SameLookup Γ s t a a := by
  have C : MP.Context Γ U :=
    ⟨A.facts,A.closed _ (.tail _ List.mem_cons_self),
      pad G.site.region (by decide),fun p i => A.closed p (.tail _ i)⟩
  intro m Δ f e x
  have o' := carry e o
  rw [Order.renameOrdered] at o'
  have u := mapTag e tag
  have v := MP.numMap e na
  let P := raw (f s) (f a) x
  let Q := raw (f t) (f a) x
  apply Bi.ofProofs
  · have b := Force.comp e (Force.addContext Δ P)
    have w := value (x:=x) (C.map b) (envMap G.env b) (extra P o') (extra P u)
      (get List.mem_cons_self)
    exact w.impI.enlarge (max_le le_rfl (fit (by change depth (P.imp Q) ≤ _; unfold P Q; lookupSize)))
      (by decide)
  · have b := Force.comp e (Force.addContext Δ Q)
    have w := reuseTail (x:=x) (A.map b) (DecoderArithmetic.Values.closedMap b paid)
      (extra Q o') (extra Q v) (extra Q u) (get List.mem_cons_self)
    exact w.impI.enlarge (max_le le_rfl (fit (by change depth (Q.imp P) ≤ _; unfold P Q; lookupSize)))
      (by decide)
end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
