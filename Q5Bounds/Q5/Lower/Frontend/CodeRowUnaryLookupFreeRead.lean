import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupFreeHead

/-! # The next-variable code of a free variable is itself -/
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
open private Line.rename_number Line.rename_pair Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.nextVar
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.initial
  from Q5Bounds.Q5.Lower.Frontend.TermLookup
variable {i j : Fin n}

theorem nextFree (E : Order.EqEnv Γ) (nu : Pf Γ (number i) 0)
    (tag : Pf Γ (tagged 1 a i) 0) : Pf Γ (next a a) 75 := by
  have small : depth (next a a) ≤ 500 := by lookupSize
  have r := Order.AtRank.refl (k:=Strong.K) (by decide) E a
  rw [nextEq] at small ⊢
  apply Fits.some i _ (small.trans (by decide))
  rw [Line.rename_and,Line.rename_number,eitherMap]
  exact (done nu).and (Fits.left _ ((done tag).and (done r)))

private theorem eitherSize (a b i : Fin n) : depth (eitherMove a b i) ≤ 500 := by
  have e := depth_rename (three a b i) (eitherMove (0 : Fin 3) 1 2)
  rw [eitherMap] at e
  exact e.le.trans (by decide +kernel)

private theorem moveEq (L : Label Γ U a 1) (u : Pf Γ (eitherMove a b i) 0) :
    Pf Γ (.eq a b) (2^225+24) := by
  have s := eitherSize a b i
  unfold eitherMove at s u
  have sz := Rejection.Trail.Native.orSize (s.trans (by decide))
  refine casesAt (d:=2^225) u (s.trans (by decide)) (of_decide_eq_true rfl) ?_ ?_
  · let P := freeMove a b i
    have t : Pf (P :: Γ) P 0 := get List.mem_cons_self
    exact pad (t.right (fit (sz.1.trans (by decide)))) (by decide)
  · let P := boundMove a b i
    have t : Pf (P :: Γ) P 0 := get List.mem_cons_self
    have no := stepped (i:=i) (L.map (Force.addContext Γ P))
      (t.right (fit (sz.2.trans (by decide))))
    exact (extra ((HF.Formula.eq a b).imp .bot) no).impI.classical.enlarge
      (of_decide_eq_true rfl) (by decide)

theorem nextEqFree (L : Label Γ U a 1) (u : Pf Γ (next a b) 24) :
    Pf Γ (.eq a b) (2^226) := by
  have s : depth (next a b) ≤ 500 := by lookupSize
  rw [nextEq] at s u
  let P := andF (number 0) (eitherMove a.succ b.succ 0)
  have t : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have c : price P ≤ Strong.K := fit (by unfold P; rw [depth_ex] at s;omega)
  have j := Strong.bind Γ P
  have p := moveEq (b:=b.succ) (i:=0) (L.map (Force.comp j (Force.addContext _ (eitherMove a.succ b.succ 0))))
    (get (Γ:=eitherMove a.succ b.succ 0 :: P :: Γ.map (rename Fin.succ)) List.mem_cons_self)
  exact pad (u.exE (q:=.eq a b) (p.inlineProof (t.right c))
    (room (s.trans (by decide))) (of_decide_eq_true rfl)) (by decide)

theorem rewriteRaw (E : Order.EqEnv Γ) (k : Pf Γ (.eq a b) (2^226))
    (u : Pf Γ (raw t b x) 24) : Pf Γ (raw t a x) (2^226+5000) := by
  have same (z : Fin n) : Pf Γ (.eq z z) (2^226+5) :=
    pad (Order.AtRank.refl (by decide) E z) (by decide)
  have m : Order.AtRank.Agree Strong.K Γ (three t b x) (three t a x) (2^226+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨same t,same t⟩
    · exact ⟨Order.AtRank.symm (by decide) E k,pad k (by decide)⟩
    · exact ⟨same x,same x⟩
  have z := Order.AtRank.congr E (raw 0 1 2) (by lookupSize) _ _ m (by decide)
  rw [rawMap,rawMap,rawDepth] at z
  exact pad (ap z u) (by decide)
end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
