import Q5Bounds.Q5.Lower.Frontend.CodeRowSubstConsIntro

/-! # Reading either end of a shifted vector

At zero the actual output is the chosen head. At a successor the shift
passes the actual output to the older assignment at the predecessor code.
Both facts are useful after the caller extends its stack.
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

open Alignment (shiftValue)
variable {l : Fin n}

private theorem headOutput (F : Shifted Γ U T q h s N)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (head : Pf Γ (.mem h U) 0)
    (ni : Pf Γ (number i) 0) (lt : Pf Γ (.mem i N) 0)
    (zero : Pf Γ (empty i) 0) (code : Pf Γ (tagged 1 r i) 0)
    (left : Pf Γ (tripleF T r s u) 0) :
    Pf Γ (.eq u h) (2^237+1040) := by
  let R := shiftValue T q h i u
  have out := F.output paid head (pad ni (by decide)) code (pad lt (by decide)) left
  have v := Alignment.atZero (F.base.map (Force.addContext Γ R)) (pad (extra R zero) (by decide))
    (T:=T) (t:=q) (h:=h) (x:=u) (get List.mem_cons_self)
  exact v.inlineProof out

private theorem tailOutput (F : Shifted Γ U T q h s N)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (head : Pf Γ (.mem h U) 0)
    (ni : Pf Γ (number i) 0) (lt : Pf Γ (.mem i N) 0)
    (succ : Pf Γ (successor j i) 0)
    (code : Pf Γ (tagged 1 r i) 0) (prev : Pf Γ (tagged 1 l j) 0)
    (left : Pf Γ (tripleF T r s u) 0) :
    Pf Γ (tripleF T l q u) (2^237+520400) := by
  let R := shiftValue T q h i u
  have out := F.output paid head (pad ni (by decide)) code (pad lt (by decide)) left
  have v := Alignment.atNext (F.base.map (Force.addContext Γ R)) (extra R succ)
    (extra R prev) (T:=T) (t:=q) (h:=h) (x:=u) (get List.mem_cons_self)
  exact v.inlineProof out

theorem firstSupply (F : Shifted Γ U T q h s N)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (head : Pf Γ (.mem h U) 0) (live : Pf Γ (.mem t U) 0)
    (term : Pf Γ (tripleF T a t h) 0)
    (keep : Pf Γ (stable U T a) 0)
    (ni : Pf Γ (number i) 0) (lt : Pf Γ (.mem i N) 0)
    (zero : Pf Γ (empty i) 0) (label : Pf Γ (.eq a w) 0) :
    Pf Γ (supply U T s t i w) (2^237+600000) := by
  refine pad (supplyIntro (d:=2^237+550012) ?_) (by decide)
  intro m Δ g e r y _ code ly agree
  have a₀ := carry e keep
  rw [stableMap] at a₀
  have same := stableAt a₀ (pad (carry e live) (by decide)) (pad ly (by decide)) agree
  refine sameIntro (d:=2^237+550000) ?_
  intro u Θ p j left right source dest
  let ex := Force.comp e j
  have Y := F.map ex
  have cc := MP.Tag.mapTag j code
  have start := headOutput (r:=p r) (u:=left) Y (closedMap ex paid) (carry ex head)
    (MP.numMap ex ni) (carry ex lt) (carry ex zero) cc source
  have eq := Order.AtRank.symm (by decide) Y.base.eq (x:=p (g a)) (y:=p (g w)) (carry ex label)
  have acted := Alignment.moveCode Y.base dest (pad eq (by decide))
  have R := carry j same
  rw [sameMap] at R
  have val := carry ex term
  rw [tripleMap] at val
  have v := sameUse R val acted
  exact pad (Order.AtRank.trans (by decide) Y.base.eq start v) (by decide)

theorem tailSupply (F : Shifted Γ U T q h s N)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (head : Pf Γ (.mem h U) 0)
    (ni : Pf Γ (number i) 0) (lt : Pf Γ (.mem i N) 0)
    (nj : Pf Γ (number j) 0) (succ : Pf Γ (successor j i) 0)
    (old : Pf Γ (supply U T q t j w) 12000) :
    Pf Γ (supply U T s t i w) (2^237+600000) := by
  refine pad (Alignment.withTagOne (d:=2^237+550028) F.base (pad nj (by decide))
    ((supplySize ..).trans (by decide)) ?_) (by decide)
  intro u Θ f k l nl prev
  rw [supplyMap]
  refine supplyIntro (d:=2^237+550012) ?_
  intro m Δ g e r y _ code ly agree
  let d := Force.comp k e
  have older := carry d old
  rw [supplyMap] at older
  have same := supplyAt older (pad (MP.numMap e nl) (by decide)) (MP.Tag.mapTag e prev)
    (pad ly (by decide)) agree
  refine sameIntro (d:=2^237+550000) ?_
  intro v Λ p b left right source dest
  let ex := Force.comp d b
  have Y := F.map ex
  have cc := MP.Tag.mapTag b code
  have pp := MP.Tag.mapTag (Force.comp e b) prev
  have start := tailOutput (r:=p r) (l:=p (g l)) (u:=left) (j:=p (g (f j))) Y (closedMap ex paid) (carry ex head)
    (MP.numMap ex ni) (carry ex lt) (carry ex succ)
    cc pp source
  have R := carry b same
  rw [sameMap] at R
  exact pad (sameUse R start dest) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
end
