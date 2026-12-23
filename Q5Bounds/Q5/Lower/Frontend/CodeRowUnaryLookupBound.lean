import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupBoundRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermTransfer

/-! # Bound lookup after pushing a head

Dropping a head and replacing a successor index by its predecessor
preserves both successful lookups and failure of uniqueness.
-/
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

private theorem dropHead (A : Base Γ) (C : MP.Context Γ U)
    (step : Pf Γ (successor i j) 0) (u : Pf Γ (tagged 0 a j) 0)
    (v : Pf Γ (tagged 0 b i) 0) (z : Pf Γ (tailOut x a t) 0) :
    Pf Γ (raw t b x) (2^226+5048) := by
  let B := andF (next a.succ 0) (raw t.succ 0 x.succ)
  have e := Strong.bind Γ B
  have y : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  have c : price B ≤ Strong.K := fit (by unfold B; lookupSize)
  have eq := nextEqBound (x:=0) (i:=i.succ) (j:=j.succ) (A.map e) (C.map e)
    (carry e step) (mapTag e u) (mapTag e v) (y.left c)
  refine z.exE (q:=raw t b x) (e:=2^226+5000) ?_
    (room (by lookupSize)) (room (by lookupSize))
  rw [rawMap]
  exact rewriteRaw (A.eq.map e) eq (y.right c)

private theorem lowerLookup (A : Base Γ) (C : MP.Context Γ U)
    (step : Pf Γ (successor i j) 0) (u : Pf Γ (tagged 0 a j) 0)
    (v : Pf Γ (tagged 0 b i) 0) (r : Pf Γ (response x a h t) 0) :
    Pf Γ (raw t b x) (2^226+6024) := by
  refine casesAt (P:=head x a h) (R:=tailOut x a t) (d:=2^226+6000)
    r (by lookupSize) (room (by lookupSize)) ?_ ?_
  · let D := head x a h
    have k : Pf (D :: Γ) D 0 := get List.mem_cons_self
    have no := noFirstSucc (C.map (Force.addContext Γ D)) (extra D step) (extra D u)
      (k.right (fit (by lookupSize)))
    exact (extra ((raw t b x).imp .bot) no).impI.classical.enlarge
      (by simp only [price,Strong.K,rawDepth,depth];decide) (by decide)
  · let P := tailOut x a t
    have e := Force.addContext Γ P
    exact pad (dropHead (x:=x) (t:=t) (A.map e) (C.map e)
      (extra P step) (extra P u) (extra P v) (get List.mem_cons_self)) (by decide)

private theorem pushBound (A : Base Γ) (paid : Order.closed n adjoinF ∈ Γ)
    (o : Pf Γ (ordered h t s) 24) (nu : Pf Γ (number i) 0)
    (step : Pf Γ (successor i j) 0) (u : Pf Γ (tagged 0 a j) 0)
    (v : Pf Γ (tagged 0 b i) 0) (k : Pf Γ (raw t b x) 0) :
    Pf Γ (raw s a x) 90136 := by
  have p : Pf Γ (tailOut x a t) 134 := by
    apply Fits.some b _ (by lookupSize)
    rw [Line.rename_and,nextMap,rawMap]
    exact (done (nextBound nu step u v)).and (done k)
  let P := response x a h t
  have q := assemble (x:=x) (a:=a) (A.map (Force.addContext Γ P)) (.tail _ paid)
    (extra P o) (get List.mem_cons_self)
  exact q.inlineProof (Fits.right _ (done p) (by lookupSize))

theorem boundTail (A : Base Γ) (G : Ground Γ U) (o : Pf Γ (ordered h t s) 24)
    (paid : Order.closed n adjoinF ∈ Γ) (ni : Pf Γ (number i) 0)
    (step : Pf Γ (successor i j) 0) (u : Pf Γ (tagged 0 a j) 0)
    (v : Pf Γ (tagged 0 b i) 0) : Rejection.Term.SameLookup Γ s t a b := by
  intro m Δ f e x
  have o' := carry e o
  rw [Order.renameOrdered] at o'
  have step' : Pf Δ (successor (f i) (f j)) 0 := carry e step
  let P := raw (f s) (f a) x
  let Q := raw (f t) (f b) x
  apply Bi.ofProofs
  · have c := Force.comp e (Force.addContext Δ P)
    have r := inspect (x:=x) (a:=f a) (envMap G.env c) (extra P o') (get List.mem_cons_self)
    have d := Force.comp c (Force.addContext _ (response x (f a) (f h) (f t)))
    have w := lowerLookup (x:=x) (h:=f h) (t:=f t) (A.map d) ((context A G).map d)
      (extra _ (extra P step')) (mapTag d u) (mapTag d v) (get List.mem_cons_self)
    exact (w.inlineProof r).impI.enlarge
      (max_le le_rfl (fit (by change depth (P.imp Q) ≤ _; unfold P Q; lookupSize))) (by decide)
  · have c := Force.comp e (Force.addContext Δ Q)
    have w := pushBound (x:=x) (A.map c) (DecoderArithmetic.Values.closedMap c paid)
      (extra Q o') (MP.numMap c ni) (extra Q step') (mapTag c u) (mapTag c v)
      (get List.mem_cons_self)
    exact w.impI.enlarge (max_le le_rfl (fit (by change depth (Q.imp P) ≤ _; unfold Q P; lookupSize)))
      (by decide)
end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
