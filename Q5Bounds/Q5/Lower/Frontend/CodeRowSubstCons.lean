import Q5Bounds.Q5.Lower.Frontend.CodeRowSubstConsRow

/-! # Validity of a nonempty substitution vector

At an arbitrary target stack, evaluate the head term and obtain a live
assignment for the tail. Use those two witnesses to build an assignment
for the entire vector. Neither the length nor its coordinates need to
be standard numerals.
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

open Rejection.Term (totality outputLive)
open Alignment (takeBoth)

private theorem atOldAssignment (scope : Force.extend f Rejection.seeded Γ) (paid : Paid Γ additional)
    (live : Pf Γ (.mem t (f (site 2))) 0) (head : Pf Γ (.mem h (f (site 2))) 0)
    (term : Pf Γ (tripleF (f (site 4)) a t h) 0)
    (keep : Pf Γ (stable (f (site 2)) (f (site 4)) a) 0)
    (old : Pf Γ (valid (f (site 2)) (f (site 4)) x b) 0)
    (nx : Pf Γ (number x) 512) (nc : Pf Γ (number c) 512)
    (tag : Pf Γ (tagged 1 c p) 0) (pr : Pf Γ (pairF a b p) 0)
    (succ : Pf Γ (successor x N) 0) :
    Pf Γ (assign (f (site 2)) (f (site 4)) N c t) (2^237+2^230+631000) := by
  have src := validAt old live
  refine pad (takeBoth (d:=2^237+2^230+630000)
    (p:=settled (f (site 2)).succ (f (site 4)).succ x.succ b.succ 0 t.succ)
    (q:=.mem 0 (f (site 2)).succ) src ((assignSize (f (site 2)) (f (site 4)) x b t).trans (by decide))
    ((assignSize ..).trans (by decide)) ?_) (by decide)
  intro Δ j row prior
  have k := carry j keep
  have v := carry j term
  rw [tripleMap] at v
  rw [stableMap] at k
  rw [assignMap]
  exact atHead (f:=Fin.succ ∘ f) (Force.comp scope j) (paid.map j) (t:=t.succ)
    (carry j live) (h:=h.succ) (carry j head) (a:=a.succ) v k
    (q:=0) row prior (MP.numMap j nx) (MP.numMap j nc)
    (MP.Tag.mapTag j tag) (MP.Tag.mapPair j pr) (N:=N.succ) (carry j succ)

private theorem atTerm (scope : Force.extend f Rejection.seeded Γ) (paid : Paid Γ additional)
    (live : Pf Γ (.mem t (f (site 2))) 0)
    (term : Pf Γ (tripleF (f (site 4)) a t h) 0)
    (keep : Pf Γ (stable (f (site 2)) (f (site 4)) a) 0)
    (old : Pf Γ (valid (f (site 2)) (f (site 4)) x b) 0)
    (na : Pf Γ (number a) 512) (nx : Pf Γ (number x) 512) (nc : Pf Γ (number c) 512)
    (tag : Pf Γ (tagged 1 c p) 0) (pr : Pf Γ (pairF a b p) 0)
    (succ : Pf Γ (successor x N) 0) :
    Pf Γ (assign (f (site 2)) (f (site 4)) N c t) (2^237+2^230+640000) := by
  let H := HF.Formula.mem h (f (site 2))
  let j := Force.addContext Γ H
  have out := outputLive (terms scope) (pad live (by decide)) na term
  have u := atOldAssignment (f:=id ∘ f) (Force.comp scope j) (paid.map j) (extra H live) (h:=h)
    (get List.mem_cons_self) (extra H term) (extra H keep) (extra H old) (extra H nx)
    (extra H nc) (extra H tag) (extra H pr) (extra H succ)
  exact pad (u.inlineProof out) (by decide)

private theorem atTarget (scope : Force.extend f Rejection.seeded Γ) (paid : Paid Γ additional)
    (live : Pf Γ (.mem t (f (site 2))) 0)
    (keep : Pf Γ (stable (f (site 2)) (f (site 4)) a) 0)
    (old : Pf Γ (valid (f (site 2)) (f (site 4)) x b) 0)
    (na : Pf Γ (number a) 512) (nx : Pf Γ (number x) 512) (nc : Pf Γ (number c) 512)
    (tag : Pf Γ (tagged 1 c p) 0) (pr : Pf Γ (pairF a b p) 0)
    (succ : Pf Γ (successor x N) 0) :
    Pf Γ (assign (f (site 2)) (f (site 4)) N c t) (2^237+2^234) := by
  have src := totality (lookupBase.map scope) (decoderGround.map scope)
    (paid.tests _ List.mem_cons_self) (terms scope) (pad live (by decide)) na
  let R := tripleF (f (site 4)).succ a.succ t.succ 0
  let Q := assign (f (site 2)) (f (site 4)) N c t
  let j := bind Γ R
  have body : Pf (R :: Γ.map (rename Fin.succ)) (rename Fin.succ Q) (2^237+2^230+640000) := by
    have u := carry j keep
    have z := carry j old
    rw [stableMap] at u
    rw [validMap] at z
    unfold Q
    rw [assignMap]
    exact atTerm (f:=Fin.succ ∘ f) (Force.comp scope j) (paid.map j) (t:=t.succ)
      (carry j live) (a:=a.succ) (h:=0) (get List.mem_cons_self) u z
      (MP.numMap j na) (MP.numMap j nx) (MP.numMap j nc)
      (MP.Tag.mapTag j tag) (MP.Tag.mapPair j pr) (N:=N.succ) (carry j succ)
  exact pad (src.exE (p:=R) (q:=Q) body (of_decide_eq_true rfl)
    (room ((assignSize (f (site 2)) (f (site 4)) N c t).trans (by decide)))) (by decide)

theorem more (scope : Force.extend f Rejection.seeded Γ) (paid : Paid Γ additional)
    (na : Pf Γ (number a) 512) (_nb : Pf Γ (number b) 512)
    (nx : Pf Γ (number x) 512) (nc : Pf Γ (number c) 512)
    (tag : Pf Γ (tagged 1 c p) 0) (pr : Pf Γ (pairF a b p) 0)
    (succ : Pf Γ (successor x i) 0)
    (stableA : Pf Γ (stable (f (site 2)) (f (site 4)) a) 0)
    (validB : Pf Γ (valid (f (site 2)) (f (site 4)) x b) 0) :
    Pf Γ (valid (f (site 2)) (f (site 4)) i c) (2^237+2^235) := by
  refine pad (validIntro (d:=2^237+2^234) ?_) (by decide)
  intro m Δ g e t live
  have u := carry e stableA
  have z := carry e validB
  rw [stableMap] at u
  rw [validMap] at z
  exact atTarget (f:=g ∘ f) (Force.comp scope e) (paid.map e) live u z
    (MP.numMap e na) (MP.numMap e nx) (MP.numMap e nc)
    (MP.Tag.mapTag e tag) (MP.Tag.mapPair e pr) (N:=g i) (carry e succ)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Leaf
end
