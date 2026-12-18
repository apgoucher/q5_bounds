import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignOutput
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPort

/-! # Reading the successor-indexed free variables from a marked assignment -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open HistoryAgreement.Graph (Ground)
open DecoderLookup (orderedDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {f : Fin n → Fin m} {p q : HF.Formula n} {R : HF.Formula (n+2)} {formula : Bool}
    {U D a b c i j r s x y u v L T w z N t l h : Fin n}

open Propositional (law)
open MP (sat satMap satDepth)
open Rejection.Term (tripleMap)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open MP.Witness.Reach (Base)
open DecoderLookup (entryDepth iffF iffDepth)
open Rejection.Trail (Fits done)
open private Line.rename_num Line.rename_pair Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Δ : List (HF.Formula m)} {P : HF.Formula n}

namespace Shifted

private theorem higher (lt : Pf Γ (.mem i L) 0) (p : Pf Γ (successor L N) 0) :
    Pf Γ (.mem i N) 2048 := by
  have h := AddAdvance.successorTest (Γ:=successor L N :: Γ)
    (a:=L) (b:=N) (AddSeed.get List.mem_cons_self) i
  have u := (h.2.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof p
  have x := Fits.left (HF.Formula.eq i L) (done lt)
  exact pad (ap u (x (of_decide_eq_true rfl))) (by decide)

theorem headBelow (A : Base Γ) (nL : Pf Γ (number L) 512)
    (p : Pf Γ (successor L N) 0) (z : Pf Γ (empty i) 0) :
    Pf Γ (.mem i N) 2048 := by
  let C := number L
  let S := successor L N
  let Z := empty i
  have w := Force.comp (Force.addContext Γ C) (Force.comp
    (Force.addContext (C::Γ) S) (Force.addContext (S::C::Γ) Z))
  have B := A.map w
  have u := DecoderArithmetic.Unpair.emptyBelow B.facts.data
    (MP.Witness.Reach.Grow.comparisons B)
    (a:=i) (x:=L) (b:=N) (AddSeed.get List.mem_cons_self)
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self))) (AddSeed.get (.tail _ List.mem_cons_self))
  have k := u.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact pad (((k.inlineProof (extra S (extra C z))).inlineProof (extra C p)).inlineProof nL)
    (by decide)

private theorem nextNumber (A : Base Γ) (jNum : Pf Γ (number j) 0)
    (p : Pf Γ (successor j i) 0) : Pf Γ (number i) 600 := by
  let q := number j
  let r := successor j i
  have v := AddAdvance.isSuccNumber ((A.facts.data.basis.env.push q).push r)
    (x:=j) (a:=i) (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  exact ((v.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof
    (extra q p)).inlineProof jNum

theorem readFree (F : Shifted Γ U T t h s N)
    (paid : Order.closed n Rejection.Term.law ∈ Γ) (head : Pf Γ (.mem h U) 0)
    (p : Pf Γ (successor L N) 0) (nj : Pf Γ (number j) 0)
    (step : Pf Γ (successor j i) 0) (lt : Pf Γ (.mem i L) 0)
    (a' : Pf Γ (tagged 1 a i) 0) (b' : Pf Γ (tagged 1 b j) 0)
    (v : Pf Γ (tripleF T a s y) 0) :
    Pf Γ (tripleF T b t y) (2^237+600000) := by
  let Q := number i
  let r := shiftValue T t h i y
  have J := F.map (Force.addContext Γ Q)
  have g := J.output (.tail _ paid) (extra Q head) (i:=i) (get List.mem_cons_self)
    (extra Q a') (extra Q (higher lt p)) (extra Q v)
  have u := atNext (F.base.map (Force.addContext Γ r)) (extra r step) (extra r b')
    (T:=T) (t:=t) (h:=h) (x:=y) (get List.mem_cons_self)
  exact pad (u.inlineProof (g.inlineProof (nextNumber F.base nj step))) (by decide)

theorem free (F : Shifted Γ U T t h s N)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (head : Pf Γ (.mem h U) 0) (p : Pf Γ (successor L N) 0) :
    Pf Γ (oldFree T s t L) (2^237+600032) := by
  refine freeIntro (d:=2^237+600018) ?_
  intro m Δ f j i k nk st lt
  refine portIntro (d:=2^237+600000) (by decide) (by decide) ?_
  intro l Θ g r a b y ta tb v
  have w := Force.comp j r
  exact (F.map w).readFree (DecoderArithmetic.Values.closedMap w paid) (carry w head)
    (carry w p) (MP.numMap r nk) (carry r st) (carry r lt) ta tb v

end Shifted
end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
