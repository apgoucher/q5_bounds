import Q5Bounds.Q5.Lower.Frontend.CodeRowSubstConsSupply
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstLeafCases
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupTag
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermInduct

/-! # Extending the vector at a chosen value of its head

Each slot request is split by the actual vector decoder. Zero is
justified by the new term's stability, and a successor is justified by
the old assignment at a strictly smaller slot.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open Rejection.Term (tripleMap)
open private Line.rename_and Line.rename_ex Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open Source.Forcing.Arithmetic.Test.Terms.Vector (getF)
open MP.Witness.Reach (Base)
open Rejection.Trail (Fits done)
open DecoderArithmetic.Values (closedMap)
open Recognize (site)
open Row.Rejection (seeded decoderGround lookupBase additional)
open Row.Rejection.Probe.Logic (Paid)
open Rejection.Probe.Logic.Refl (terms)
open Rejection.Probe.Logic.Special.Alignment (free freeMap same sameMap sameSize sameIntro sameUse)
open Alignment (Shifted)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {U T N v i j a b c p w t s x y z q u h r : Fin n} {f : Fin 17 → Fin n}
  {Q : HF.Formula n}

theorem atVector (F : Shifted Γ U T q h s N)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (head : Pf Γ (.mem h U) 0) (live : Pf Γ (.mem t U) 0)
    (term : Pf Γ (tripleF T a t h) 0)
    (keep : Pf Γ (stable U T a) 0) (old : Pf Γ (settled U T x b q t) 0)
    (nx : Pf Γ (number x) 512) (nc : Pf Γ (number c) 512)
    (tag : Pf Γ (tagged 1 c p) 0) (pr : Pf Γ (pairF a b p) 0)
    (succ : Pf Γ (successor x N) 0) :
    Pf Γ (settled U T N c s t) (2^237+2^230+610000) := by
  refine pad (settledIntro (d:=2^237+600000+2^230) ?_) (by decide)
  intro m Δ g e i w ni lt nw src
  have X := F.map e
  refine cases (Lookup.context X.base X.ground) (MP.numMap e nc) (pad ni (by decide))
    (MP.Tag.mapTag e tag) (MP.Tag.mapPair e pr) src ((supplySize ..).trans (by decide)) ?_ ?_
  · intro u Θ k l zero label
    rw [supplyMap]
    let j := Force.comp e l
    have s₀ := carry j keep
    rw [stableMap] at s₀
    have he := carry j term
    rw [tripleMap] at he
    exact firstSupply (F.map j) (closedMap j paid) (carry j head) (carry j live)
      (a:=k (g a)) (t:=k (g t)) he s₀ (MP.numMap l ni) (carry l lt) zero label
  intro u Θ k l r nr step entry
  rw [supplyMap]
  let j := Force.comp e l
  have Y := F.map j
  have low := Alignment.belowPred Y.ground (MP.numMap j nx)
    (w:=k (g N)) (carry j succ) (i:=k i) (carry l lt) step
  have tail := carry j old
  rw [settledMap] at tail
  have older := settledAt tail (pad nr (by decide)) low (pad (MP.numMap l nw) (by decide)) entry
  exact tailSupply Y (closedMap j paid) (carry j head) (MP.numMap l ni) (carry l lt) nr step
    (pad older (by decide))

theorem atHead (scope : Force.extend f Rejection.seeded Γ) (paid : Paid Γ additional)
    (live : Pf Γ (.mem t (f (site 2))) 0) (head : Pf Γ (.mem h (f (site 2))) 0)
    (term : Pf Γ (tripleF (f (site 4)) a t h) 0)
    (keep : Pf Γ (stable (f (site 2)) (f (site 4)) a) 0)
    (old : Pf Γ (settled (f (site 2)) (f (site 4)) x b q t) 0)
    (prior : Pf Γ (.mem q (f (site 2))) 0)
    (nx : Pf Γ (number x) 512) (nc : Pf Γ (number c) 512)
    (tag : Pf Γ (tagged 1 c p) 0) (pr : Pf Γ (pairF a b p) 0)
    (succ : Pf Γ (successor x N) 0) :
    Pf Γ (assign (f (site 2)) (f (site 4)) N c t) (2^237+2^230+630000) := by
  refine pad (atShift (d:=2^237+2^230+610036) scope paid (pad prior (by decide))
    head nx succ ((assignSize ..).trans (by decide)) ?_) (by decide)
  intro m Δ g e s F
  have a₀ := carry e keep
  have a₁ := carry e old
  rw [stableMap] at a₀
  rw [settledMap] at a₁
  have he := carry e term
  rw [tripleMap] at he
  have row := atVector F ((paid.map e).tests _ List.mem_cons_self) (carry e head)
    (t:=g t) (carry e live) (a:=g a) he a₀ a₁ (MP.numMap e nx)
    (MP.numMap e nc) (MP.Tag.mapTag e tag) (MP.Tag.mapPair e pr) (carry e succ)
  rw [assignMap]
  apply Fits.some s _ ((assignSize ..).trans (by decide))
  rw [Line.rename_and,settledMap,rename]
  exact ((done row).and (done F.assigned)).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
end
