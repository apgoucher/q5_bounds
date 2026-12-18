import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupTopZero
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachAddressCong
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagProduct

/-! # The tag of a bound variable determines its predecessor index -/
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

variable {k y : Fin n}
open MP.Witness.Reach.Pure (pairFunctional zeroUnique)

private theorem bindPair (A : Base Γ) (r : Pf Γ (numeralF x 0) 24)
    (s : Pf Γ (numeralF y 0) 24) (p : Pf Γ (pairF x i a) 24)
    (q : Pf Γ (pairF y j b) 24) (e : Pf Γ (.eq i j) d) :
    Pf Γ (.eq a b) (d+500000) := by
  let P := numeralF x 0
  let Q := numeralF y 0
  let R := pairF x i a
  let S := pairF y j b
  let Z := HF.Formula.eq i j
  have z := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q)
  have w := Force.comp (Force.addContext (Q::P::Γ) R) (Force.addContext (R::Q::P::Γ) S)
  have B := A.map (Force.comp z (Force.comp w (Force.addContext (S::R::Q::P::Γ) Z)))
  have u := zeroUnique (x:=x) (y:=y) B
    (AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have h := pairFunctional (z:=a) (w:=b) (y:=i) (j:=j) B u (AddSeed.get List.mem_cons_self)
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self))) (AddSeed.get (.tail _ List.mem_cons_self))
  have t := (h.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof
    (extra S (extra R (extra Q (extra P e))))
  have t' := (t.inlineProof (extra R (extra Q (extra P q)))).inlineProof
    (extra Q (extra P p))
  exact pad ((t'.inlineProof (extra P s)).inlineProof r) (by omega)

theorem boundCodeSame (A : Base Γ) (p : Pf Γ (tagged 0 a i) 0)
    (q : Pf Γ (tagged 0 b j) 24) (e : Pf Γ (.eq i j) d) : Pf Γ (.eq a b) (d+501000) := by
  refine pad (openTag (p:=.eq a b) (e:=d+500100) (by decide) p
    (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f h x u l
  rw [rename]
  refine pad (openTag (p:=.eq (f a) (f b)) (e:=d+500000) (by decide) (mapTag h q)
    (of_decide_eq_true rfl) ?_) (by omega)
  intro m' Δ' g k y v r
  exact bindPair (A.map (Force.comp h k)) (MP.Tag.mapLit k u) v
    (MP.Tag.mapPair k l) r (carry (Force.comp h k) e)

private theorem earlier (A : Base Γ) (C : MP.Context Γ U)
    (s : Pf Γ (successor i j) 0) (u : Pf Γ (tagged 0 a j) 0)
    (t : Pf Γ (successor l k) 24) (v : Pf Γ (tagged 0 a k) 24) :
    Pf Γ (.eq i l) (2^225+2000) := by
  have c := Order.AtRank.refl (k:=Strong.K) (by decide) A.eq
  have eq := cancelTag C (by decide) u v (pad (c a) (by decide))
  have m : Order.AtRank.Agree Strong.K Γ (two i j) (two i k) (2^225+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0)
    · exact ⟨pad (c i) (by decide),pad (c i) (by decide)⟩
    · exact ⟨pad eq (by decide),Order.AtRank.symm (by decide) A.eq eq⟩
  have r := Order.AtRank.congr A.eq (successor 0 1) (of_decide_eq_true rfl) _ _ m (by decide)
  have w : Pf Γ (successor i k) (2^225+280) := pad (ap r s) (of_decide_eq_true rfl)
  let P := successor i k
  have z := Rejection.Flag.samePred (x:=i) (A.map (Force.addContext Γ P))
    (get List.mem_cons_self) (extra P (pad t (by decide)))
  exact pad (z.inlineProof w) (by decide)

theorem earlierIndex (A : Base Γ) (C : MP.Context Γ U)
    (s : Pf Γ (successor i j) 0) (v : Pf Γ (tagged 0 a j) 0)
    (w : Pf Γ (successorTag a l) 24) : Pf Γ (.eq i l) (2^225+2048) := by
  let R := andF (successor l.succ 0) (tagged 0 a.succ 0)
  have t : Pf (R :: Γ.map (rename Fin.succ)) R 0 := get List.mem_cons_self
  have r : depth R ≤ 1000 := by
    have p := MP.Tag.tagSize (k:=0) (by decide) a.succ 0
    unfold R
    rw [depth_and,show depth (successor l.succ 0) = 7 from rfl]
    omega
  have b := Strong.bind Γ R
  exact w.exE (q:=.eq i l) (earlier (i:=i.succ) (j:=j.succ) (l:=l.succ) (k:=0)
    (A.map b) (C.map b) (carry b s) (mapTag b v)
    (t.left (fit (r.trans (by decide)))) (t.right (fit (r.trans (by decide)))))
    (room (by change depth (ex R) ≤ _; rw [depth_ex]; omega)) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
