import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignUse
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPushRead

/-! # Free ports and the newly bound head survive a common push

Read the variable under the left push, lower its code to the old
directory, use the stored comparison, then lift through the right
push. Only the right bound code needs to change in the head case.
-/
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
open private Shifted.nextNumber from Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignRead
variable {s' t' : Fin n}

namespace Push

private theorem dropFree (C : Push Γ U T h s t s' t') (ni : Pf Γ (number i) 0)
    (ta : Pf Γ (tagged 1 a i) 0) :
    Pf Γ (equalAt T s' s a a) (2^232) :=
  C.dropVal (by decide) ta ta
    (Lookup.freeTail C.base C.ground (pad C.left (by decide)) C.paid ni ta)

private theorem stayFree (C : Push Γ U T h s t s' t')
    (u : Pf Γ (port 1 1 T s t i j) 60)
    (ni : Pf Γ (number i) 0) (nj : Pf Γ (number j) 0)
    (ta : Pf Γ (tagged 1 a i) 0) (tb : Pf Γ (tagged 1 b j) 0)
    (p : Pf Γ (tripleF T a s' y) 0) :
    Pf Γ (tripleF T b t' y) (2^234) := by
  have a₀ := C.dropFree ni ta
  have eq := portUse (by decide) (by decide) u ta tb
  have b₀ := C.liftVal (by decide) tb tb
    (Lookup.freeTail C.base C.ground (pad C.right (by decide)) C.paid nj tb)
  exact pad (equalUse b₀ (equalUse eq (equalUse a₀ p))) (by decide)

theorem free (C : Push Γ U T h s t s' t') (u : Pf Γ (oldFree T s t N) 0) :
    Pf Γ (oldFree T s' t' N) (2^236) := by
  refine pad (freeIntro (d:=2^235+18) ?_) (by decide)
  intro m Δ f e i j nj step lt
  refine portIntro (d:=2^235) (by decide) (by decide) ?_
  intro l Θ g r a b y ta tb v
  let k := Force.comp e r
  let B := number (g i)
  have q := carry k u
  rw [freeMap] at q
  have w := oldFreeUse q (MP.numMap r nj) (i:=g i) (carry r step) (carry r lt)
  have p := (C.map (Force.comp k (Force.addContext Θ B))).stayFree
    (extra B w) (get List.mem_cons_self) (extra B (MP.numMap r nj))
    (extra B ta) (extra B tb) (extra B v)
  exact pad (p.inlineProof (Shifted.nextNumber (C.base.map k) (MP.numMap r nj)
    (i:=g i) (carry r step))) (by decide)

private theorem stayHead (C : Push Γ U T h s t s' t')
    (u : Pf Γ (port 1 0 T s t i z) 60)
    (ni : Pf Γ (number i) 0) (nz : Pf Γ (number z) 0)
    (step : Pf Γ (successor z w) 0)
    (ta : Pf Γ (tagged 1 a i) 0) (tb : Pf Γ (tagged 0 b w) 0)
    (p : Pf Γ (tripleF T a s' y) 0) :
    Pf Γ (tripleF T b t' y) (2^234+10000) := by
  refine withTagZero (i:=z) C.base (pad nz (by decide)) (of_decide_eq_true rfl) ?_
  intro m Δ f e c _ tc
  have W := C.map e
  have q := carry e u
  rw [portMap] at q
  have va := MP.Tag.mapTag e ta
  have vb := MP.Tag.mapTag e tb
  have a₀ := W.dropFree (MP.numMap e ni) va
  have eq := portUse (by decide) (by decide) q va tc
  have b₀ := W.liftVal (by decide) vb tc
    (Lookup.boundTail W.base W.ground (pad W.right (by decide)) W.paid (MP.numMap e nz)
      (carry e step) vb tc)
  have t := carry e p
  rw [tripleMap] at t ⊢
  exact pad (equalUse b₀ (equalUse eq (equalUse a₀ t))) (by decide)

theorem headPort (C : Push Γ U T h s t s' t') (u : Pf Γ (oldHead T s t z) 0)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0) :
    Pf Γ (oldHead T s' t' w) (2^236) := by
  refine pad (headIntro (d:=2^235+18) ?_) (by decide)
  intro m Δ f e i ei
  refine portIntro (d:=2^235) (by decide) (by decide) ?_
  intro l Θ g r a b y ta tb v
  let k := Force.comp e r
  let B := number (g i)
  let S := number (g (f z))
  have q := carry k u
  rw [headMap] at q
  have a₀ := oldHeadUse q (i:=g i) (carry r ei)
  have ni := (((C.base.map k).facts.data.basis.env.push (empty (g i))).zero
    (x:=g i) (AddSeed.get List.mem_cons_self)).enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have ext := Force.comp (Force.addContext Θ B) (Force.addContext (B::Θ) S)
  have p := (C.map (Force.comp k ext)).stayHead (extra S (extra B a₀))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (w:=g (f w)) (extra S (extra B (carry k step)))
    (extra S (extra B ta)) (extra S (extra B tb)) (extra S (extra B v))
  exact pad ((p.inlineProof (extra B (MP.numMap (f:=g ∘ f) k nz))).inlineProof
    (ni.inlineProof (carry r ei))) (by decide)

end Push
end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
