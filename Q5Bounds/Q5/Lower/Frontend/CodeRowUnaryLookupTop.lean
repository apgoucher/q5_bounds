import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupTopZero

/-! # The value at bound index zero in a nonempty stack

The head is admissible by a one-row lookup history. Every other history
at index zero gives the same value because advancing to the tail would
require a successor equation with output zero.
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

open GuardRewrite.Lookup (originalOnly originalOnlyDepth)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
variable {T : Fin n}

private theorem headRead (A : Base Γ) (paid : Order.closed n adjoinF ∈ Γ)
    (o : Pf Γ (ordered h t s) 0) (v : Pf Γ (tagged 0 a i) 0)
    (z : Pf Γ (empty i) 0) : Pf Γ (raw s a h) 90100 := by
  have f : Pf Γ (first a) 36 := by
    have small : depth (first a) ≤ 500 := by lookupSize
    rw [firstEq] at small ⊢
    apply Fits.some i _ (small.trans (by decide))
    rw [Line.rename_and,tagMap]
    exact (done z).and (done v)
  let R := response h a h t
  have r : Pf Γ R 73 := by
    have l := Order.AtRank.refl (k:=Strong.K) (by decide) A.eq h
    exact Fits.left _ ((done l).and (done f)) (by lookupSize)
  have b := assemble (x:=h) (a:=a) (A.map (Force.addContext Γ R)) (.tail _ paid)
    (extra R (pad o (by decide))) (get List.mem_cons_self)
  exact pad (b.inlineProof r) (by decide)

private theorem extractHead (C : MP.Context Γ U) (v : Pf Γ (tagged 0 a i) 0)
    (z : Pf Γ (empty i) 0) (r : Pf Γ (response x a h t) 0) :
    Pf Γ (.eq x h) (2^226+124) := by
  refine casesAt (P:=head x a h) (R:=tailOut x a t) (d:=2^226+100)
    r (by lookupSize) (of_decide_eq_true rfl) ?_ ?_
  · let P := head x a h
    have k : Pf (P :: Γ) P 0 := get List.mem_cons_self
    exact pad (k.left (fit (by lookupSize))) (by decide)
  · let P := tailOut x a t
    let R := andF (next a.succ 0) (raw t.succ 0 x.succ)
    have k : Pf (P :: Γ) P 0 := get List.mem_cons_self
    have u : Pf (R :: (P :: Γ).map (rename Fin.succ)) R 0 := get List.mem_cons_self
    have b := Force.comp (Force.addContext Γ P) (Strong.bind _ R)
    have w := noNext (b:=0) (C.map b) (mapTag b v) (carry b z)
      (u.left (fit (by lookupSize)))
    have no := k.exE (q:=.bot) w (room (by lookupSize)) (of_decide_eq_true rfl)
    exact (extra ((HF.Formula.eq x h).imp .bot) no).impI.classical.enlarge
      (of_decide_eq_true rfl) (by decide)

private theorem onlyHead (A : Base Γ) (G : Ground Γ U) (paid : Order.closed n adjoinF ∈ Γ)
    (l : Pf Γ (.mem h U) 0) (o : Pf Γ (ordered h t s) 0) (v : Pf Γ (tagged 0 a i) 0)
    (z : Pf Γ (empty i) 0) : Pf Γ (originalOnly U s a h) (2^227) := by
  let P := raw s.succ a.succ 0
  let Q := HF.Formula.mem 0 U.succ
  have b := Force.comp (Strong.bind Γ Q) (Force.addContext _ P)
  have o' := carry b o
  rw [Order.renameOrdered] at o'
  have r := inspect (x:=0) (a:=a.succ) (envMap G.env b)
    (pad o' (by decide)) (get List.mem_cons_self)
  let R := response 0 a.succ h.succ t.succ
  have d := Force.comp b (Force.addContext _ R)
  have u := extractHead (x:=0) (h:=h.succ) (t:=t.succ)
    ((context A G).map d) (mapTag d v) (carry d z) (get List.mem_cons_self)
  have e := u.inlineProof r
  have hs := headRead A paid o v z
  have hq : Fits Γ (originalOnly U s a h) (2^226+124+60000+2+2+4+24+24) :=
    (done l).and ((done hs).and (Fits.all (Fits.imp (Fits.imp (done e)))))
  exact pad (hq (by rw [originalOnlyDepth];decide)) (by decide)

theorem top (A : Base Γ) (G : Ground Γ U) (paid : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem s U) 8192) (head : Pf Γ (.mem h U) 0)
    (stack : Pf Γ (ordered h t s) 0) (na : Pf Γ (number a) 512)
    (tag : Pf Γ (tagged 0 a i) 0) (zero : Pf Γ (empty i) 0) :
    Pf Γ (tripleF T a s h) (2^231+2^230) := by
  let R := originalOnly U s a h
  have e := Force.addContext Γ R
  have b := Rejection.Term.fromUnique (x:=h) (A.map e) (G.map e)
    (extra R terms) (extra R live) (extra R na) (extra R tag) (by decide)
    (get List.mem_cons_self)
  exact pad (b.inlineProof (onlyHead A G paid head stack tag zero)) (by decide)
end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
