import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupTag
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupFreeRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermUnique

/-! # Index zero cannot select a variable in the tail -/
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

open private eitherSize from Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupFreeRead
open private HistoryAgreement.member from Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementNumbers

private theorem notSucc (C : MP.Context Γ U) (u : Pf Γ (tagged 0 a i) 0)
    (z : Pf Γ (empty i) 0) (k : Pf Γ (successor j x) 24)
    (v : Pf Γ (tagged 0 a x) 24) : Pf Γ .bot (2^225+24) := by
  have r := Order.AtRank.refl (k:=Strong.K) (by decide) C.env a
  have q := cancelTag C (by decide) u v (pad r (by decide))
  have m := Order.AtRank.mem (by decide) C.env
    (Order.AtRank.refl (by decide) C.env j) (Order.AtRank.symm (by decide) C.env q)
  have e : Pf Γ ((HF.Formula.mem j i).imp .bot) 2 :=
    (z.allE j).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap e (ap m (HistoryAgreement.member C.env k))) (by decide)

private theorem noLater (C : MP.Context Γ U) (u : Pf Γ (tagged 0 a i) 0)
    (z : Pf Γ (empty i) 0) (w : Pf Γ (successorTag a j) 24) :
    Pf Γ .bot (2^225+72) := by
  let R := andF (successor j.succ 0) (tagged 0 a.succ 0)
  have t : Pf (R :: Γ.map (rename Fin.succ)) R 0 := get List.mem_cons_self
  have r : depth R ≤ 1000 := by
    have p := MP.Tag.tagSize (k:=0) (by decide) a.succ 0
    unfold R
    rw [depth_and,show depth (successor j.succ 0) = 7 from rfl]
    omega
  have b := Strong.bind Γ R
  exact w.exE (q:=.bot) (notSucc (j:=j.succ) (x:=0) (C.map b) (mapTag b u) (carry b z)
    (t.left (fit (r.trans (by decide)))) (t.right (fit (r.trans (by decide)))))
    (room (by change depth (ex R) ≤ _; rw [depth_ex]; omega)) (of_decide_eq_true rfl)

private theorem noEither (C : MP.Context Γ U) (u : Pf Γ (tagged 0 a i) 0)
    (z : Pf Γ (empty i) 0) (w : Pf Γ (eitherMove a b j) 0) :
    Pf Γ .bot (2^225+124) := by
  have s := eitherSize a b j
  unfold eitherMove at s w
  have sz := Rejection.Trail.Native.orSize (s.trans (by decide))
  refine casesAt (d:=2^225+100) w (s.trans (by decide)) (of_decide_eq_true rfl) ?_ ?_
  · let P := freeMove a b j
    have t : Pf (P :: Γ) P 0 := get List.mem_cons_self
    exact Rejection.Term.tagConflict (C.map (Force.addContext Γ P)) (extra P u)
      (t.left (fit (sz.1.trans (by decide)))) (by decide) (by decide) (by decide)
  · let P := boundMove a b j
    have t : Pf (P :: Γ) P 0 := get List.mem_cons_self
    exact pad (noLater (j:=j) (C.map (Force.addContext Γ P)) (extra P u) (extra P z)
      (t.right (fit (sz.2.trans (by decide))))) (by decide)

theorem noNext (C : MP.Context Γ U) (u : Pf Γ (tagged 0 a i) 0)
    (z : Pf Γ (empty i) 0) (w : Pf Γ (next a b) 24) :
    Pf Γ .bot (2^226) := by
  have s : depth (next a b) ≤ 500 := by lookupSize
  rw [nextEq] at s w
  let P := andF (number 0) (eitherMove a.succ b.succ 0)
  have t : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have c : price P ≤ Strong.K := fit (by unfold P; rw [depth_ex] at s;omega)
  have j := Force.comp (Strong.bind Γ P) (Force.addContext _ (eitherMove a.succ b.succ 0))
  have p := noEither (b:=b.succ) (j:=0) (C.map j) (mapTag j u) (carry j z)
    (get (Γ:=eitherMove a.succ b.succ 0 :: P :: Γ.map (rename Fin.succ)) List.mem_cons_self)
  exact pad (w.exE (q:=.bot) (p.inlineProof (t.right c))
    (room (s.trans (by decide))) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
