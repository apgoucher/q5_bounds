import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupBoundTag

/-! # The next bound variable is the slot at the predecessor -/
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

open private Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private eitherSize from Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupFreeRead
open private notSucc from Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupTopZero

theorem nextBound (nu : Pf Γ (number i) 0) (s : Pf Γ (successor i j) 0)
    (u : Pf Γ (tagged 0 a j) 0) (v : Pf Γ (tagged 0 b i) 0) : Pf Γ (next a b) 98 := by
  have f : Fits Γ (successorTag a i) 36 := by
    unfold successorTag
    apply Fits.some j
    rw [Line.rename_and,tagMap]
    exact (done s).and (done u)
  have small : depth (next a b) ≤ 500 := by lookupSize
  rw [nextEq] at small ⊢
  apply Fits.some i _ (small.trans (by decide))
  rw [Line.rename_and,Line.rename_number,eitherMap]
  exact (done nu).and (Fits.right _ ((done v).and f))

theorem noFirstSucc (C : MP.Context Γ U) (s : Pf Γ (successor i j) 0)
    (u : Pf Γ (tagged 0 a j) 0) (w : Pf Γ (first a) 24) :
    Pf Γ .bot (2^225+124) := by
  rw [firstEq] at w
  let R := andF (empty 0) (tagged 0 a.succ 0)
  have r : depth R ≤ 1000 := by
    have p := MP.Tag.tagSize (k:=0) (by decide) a.succ 0
    unfold R
    rw [depth_and,show depth (empty (0 : Fin (n+1))) = 2 from rfl]
    omega
  have t : Pf (R :: Γ.map (rename Fin.succ)) R 0 := get List.mem_cons_self
  let P := tagged 0 a.succ 0
  let Q := empty (0 : Fin (n+1))
  have k := Force.comp (Strong.bind Γ R) (Force.comp (Force.addContext _ P)
    (Force.addContext _ Q))
  have d := notSucc (j:=i.succ) (x:=j.succ) (i:=0) (C.map k)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (pad (carry k s) (by decide)) (pad (mapTag k u) (by decide))
  have c := fit (r.trans (by decide))
  have b := (d.inlineProof (extra P (t.left c))).inlineProof (t.right c)
  exact pad (w.exE (q:=.bot) b
    (room (by change depth (ex R) ≤ _; rw [depth_ex]; omega)) (of_decide_eq_true rfl)) (by decide)

private theorem movePred (A : Base Γ) (C : MP.Context Γ U) (s : Pf Γ (successor i j) 0)
    (u : Pf Γ (tagged 0 a j) 0) (v : Pf Γ (tagged 0 b i) 0)
    (w : Pf Γ (eitherMove a x l) 0) :
    Pf Γ (.eq b x) (2^225+510024) := by
  have h := eitherSize a x l
  unfold eitherMove at h w
  have sz := Rejection.Trail.Native.orSize (h.trans (by decide))
  refine casesAt (d:=2^225+510000) w (h.trans (by decide)) (of_decide_eq_true rfl) ?_ ?_
  · let P := freeMove a x l
    have t : Pf (P :: Γ) P 0 := get List.mem_cons_self
    have no := Rejection.Term.tagConflict (C.map (Force.addContext Γ P)) (extra P u)
      (t.left (fit (sz.1.trans (by decide)))) (by decide) (by decide) (by decide)
    exact (extra ((HF.Formula.eq b x).imp .bot) no).impI.classical.enlarge
      (of_decide_eq_true rfl) (by decide)
  · let P := boundMove a x l
    have t : Pf (P :: Γ) P 0 := get List.mem_cons_self
    have k := Force.addContext Γ P
    have e := earlierIndex (l:=l) (A.map k) (C.map k) (extra P s) (extra P u)
      (t.right (fit (sz.2.trans (by decide))))
    exact pad (boundCodeSame (A.map k) (extra P v)
      (t.left (fit (sz.2.trans (by decide)))) e) (by decide)

theorem nextEqBound (A : Base Γ) (C : MP.Context Γ U) (s : Pf Γ (successor i j) 0)
    (u : Pf Γ (tagged 0 a j) 0) (v : Pf Γ (tagged 0 b i) 0)
    (w : Pf Γ (next a x) 24) : Pf Γ (.eq b x) (2^226) := by
  have h : depth (next a x) ≤ 500 := by lookupSize
  rw [nextEq] at h w
  let P := andF (number 0) (eitherMove a.succ x.succ 0)
  have t : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have c : price P ≤ Strong.K := fit (by unfold P; rw [depth_ex] at h;omega)
  have k := Force.comp (Strong.bind Γ P) (Force.addContext _ (eitherMove a.succ x.succ 0))
  have p := movePred (i:=i.succ) (j:=j.succ) (x:=x.succ) (l:=0)
    (A.map k) (C.map k) (carry k s) (mapTag k u) (mapTag k v)
    (get List.mem_cons_self)
  exact pad (w.exE (q:=.eq b x) (p.inlineProof (t.right c))
    (room (h.trans (by decide))) (of_decide_eq_true rfl)) (by decide)
end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
