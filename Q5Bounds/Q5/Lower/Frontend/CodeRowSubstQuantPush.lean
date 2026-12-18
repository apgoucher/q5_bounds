import Q5Bounds.Q5.Lower.Frontend.CodeRowSubstConsIntro
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstVariable
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflQuantBound

/-! # Keeping a vector assignment under a new binder

The same vector entries work on both sides of the binder. Any stack
agreeing with the extended right stack on free variables also agrees
with its tail. The original slot contract therefore accepts that stack.
On the left, a free variable read can be passed to the tail unchanged.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf pad get carry fit ap extra)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF)
open Rejection.Probe.Logic.Special.Alignment (free freeMap freeSize same sameMap sameSize)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {U T D N i j w v a b x y z s t h l r s' t' : Fin n}
open Rejection.Probe.Logic.Special.Alignment (freeIntro atFree sameIntro sameUse bound extendBound)
open Alignment (Push equalAt equalMap equalUse)
open Rejection.Probe.Logic.Vac (explicitTail)
open DecoderArithmetic (done)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion

private theorem moveRead (p : Pf Γ (same T s t a b) d)
    (q : Pf Γ (equalAt T s' s a a) (2^232)) :
    Pf Γ (same T s' t a b) (max d (2^232)+32) := by
  refine sameIntro (d:=max d (2^232)+20) ?_
  intro m Δ g e u v left right
  have r := carry e p
  have z := carry e q
  rw [sameMap] at r
  rw [equalMap] at z
  exact pad (sameUse r (equalUse z left) right) (by omega)

private theorem freeTail (C : Push Γ U T h s t s' t') (p : Pf Γ (free T t' y) 0) :
    Pf Γ (free T t y) (2^232+46) := by
  refine freeIntro (d:=2^232+32) ?_
  intro m Δ g e i a ni na tag
  have F := C.map e
  have q := carry e p
  rw [freeMap] at q
  have l : Rejection.Term.SameLookup Δ (g t') (g t) a a :=
    explicitTail F.base F.ground (pad F.right (by decide)) F.paid ni tag
  exact moveRead (atFree q ni na tag) (F.liftVal (by decide) tag tag l)

theorem pushSlot (C : Push Γ U T h s t s' t') (p : Pf Γ (supply U T s t i w) 522)
    (ni : Pf Γ (number i) 0) :
    Pf Γ (supply U T s' t' i w) (2^232+104) := by
  refine Leaf.supplyIntro (d:=2^232+88) ?_
  intro m Δ g e a y na tag live agree
  have F := C.map e
  have q := carry e p
  rw [supplyMap] at q
  have l : Rejection.Term.SameLookup Δ (g s') (g s) a a :=
    explicitTail F.base F.ground (pad F.left (by decide)) F.paid (MP.numMap e ni) tag
  have z := supplyAt q (pad na (by decide)) tag (pad live (by decide)) (freeTail F agree)
  exact moveRead z (F.dropVal (by decide) tag tag l)

theorem pushSettled (C : Push Γ U T h s t s' t') (p : Pf Γ (settled U T N v s t) 24) :
    Pf Γ (settled U T N v s' t') (2^232+120) := by
  refine Leaf.settledIntro (d:=2^232+104) ?_
  intro m Δ g e i w ni lt nw row
  have q := carry e p
  rw [settledMap] at q
  exact pushSlot (C.map e) (settledAt q (pad ni (by decide)) lt (pad nw (by decide)) row) ni

theorem pushAligned (C : Push Γ U T h s t s' t') (p : Pf Γ (aligned U T N v z s t) 0)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0) :
    Pf Γ (aligned U T N v w s' t') (2^232+20286) := by
  have a₀ := MP.parts p ((alignedSize ..).trans (by decide))
  have a₁ := MP.parts a₀.2.1 a₀.2.2.2
  have a₂ := MP.parts a₁.2.1 a₁.2.2.2
  have f := pushSettled C a₀.1
  have b := extendBound C (pad a₂.2.1 (by decide)) nz step
  have out := (done f).and ((done C.us').and ((done C.ut').and (done b)))
  exact out (fit ((alignedSize ..).trans (by decide)))

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst
end
