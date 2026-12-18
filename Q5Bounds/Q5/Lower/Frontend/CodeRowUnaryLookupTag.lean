import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupFreeHead

/-! # Reading the index of a variable from its tag -/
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

open private MP.Tag.changeOutput from Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagCases
theorem context (A : Base Γ) (G : Ground Γ U) : MP.Context Γ U :=
  ⟨A.facts,A.closed _ (.tail _ List.mem_cons_self),pad G.site.region (by decide),
    fun p hp => A.closed p (.tail _ hp)⟩

theorem cancelTag {k : Nat} (C : MP.Context Γ U) (small : k ≤ 28)
    (p : Pf Γ (tagged k a i) 0) (q : Pf Γ (tagged k b j) 24)
    (eq : Pf Γ (.eq a b) 24) : Pf Γ (.eq i j) (2^225) := by
  refine pad (openTag (p:=.eq i j) (e:=2^224+4000) small p
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f h x _ l
  rw [rename]
  refine pad (openTag (p:=.eq (f i) (f j)) (e:=2^224+3000) small (mapTag h q)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Δ' g h' y _ r
  have d := Force.comp h h'
  have t := carry d eq
  rw [rename] at t
  have u := MP.Tag.changeOutput (C.map d) (pad t (by decide)) (MP.Tag.mapPair (f:=g) h' l)
  rw [rename]
  exact pad (MP.Tag.cancel MP.Tag.Shell.injective (C.map d) u r).2 (by decide)

theorem sameTag (A : Base Γ) (G : Ground Γ U) (p : Pf Γ (tagged 1 a i) 0)
    (q : Pf Γ (tagged 1 b j) 0) (eq : Pf Γ (.eq a b) 24) :
    Pf Γ (.eq i j) (2^234) :=
  pad (cancelTag (context A G) (by decide) p (pad q (by decide)) eq) (by decide)
end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
