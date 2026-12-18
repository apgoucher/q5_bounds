import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignUse
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftRead

/-! # Initial variable rows of the two binder scans

A strengthening reverses the two printed columns of the table. This
puts the extra slot on the same side of the semantic comparison for
both rules. In that case the arity in the parent is one less than
the bound governing the comparison.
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

theorem boundRow {head : Bool} (lt : Pf Γ (.mem i z) 0) (ta : Pf Γ (tagged 0 a i) 0) :
    Pf Γ (scanned head false U T D N z a a) 250 := by
  have p (b : Bool) : Pf Γ (matching b false U T D N z a a) 250 := by
    refine matchingIntro (d:=240) ?_
    intro m Δ f e s t p
    have r := oldBoundUse (matchingParts p).2.2.2.1 (i:=f i) (carry e lt)
    have u := MP.Tag.mapTag e ta
    exact pad (portUse (by decide) (by decide) r u u) (by decide)
  cases head
  · exact p false
  · exact p true

theorem headRow (ei : Pf Γ (empty i) 0) (ta : Pf Γ (tagged 1 a i) 0)
    (tb : Pf Γ (tagged 0 b z) 0) :
    Pf Γ (scanned true false U T D N z a b) 250 := by
  refine matchingIntro (head:=true) (d:=240) ?_
  intro m Δ f e s t p
  have r := oldHeadUse (z:=f z) (matchingParts p).2.2.2.2 (i:=f i) (carry e ei)
  exact pad (portUse (by decide) (by decide) r (MP.Tag.mapTag e ta) (MP.Tag.mapTag e tb))
    (by decide)

theorem freeRow {head : Bool} (nj : Pf Γ (number j) 0)
    (step : Pf Γ (successor j i) 0) (lt : Pf Γ (.mem i N) 0)
    (ta : Pf Γ (tagged 1 a i) 0) (tb : Pf Γ (tagged 1 b j) 0) :
    Pf Γ (matching head false U T D N z a b) 250 := by
  refine matchingIntro (d:=240) ?_
  intro m Δ f e s t p
  have r := oldFreeUse (matchingParts p).2.2.1 (MP.numMap e nj)
    (i:=f i) (carry e step) (carry e lt)
  exact pad (portUse (by decide) (by decide) r (MP.Tag.mapTag e ta) (MP.Tag.mapTag e tb))
    (by decide)

theorem generalFree (nj : Pf Γ (number j) 0)
    (step : Pf Γ (successor j i) 0) (lt : Pf Γ (.mem i N) 0)
    (ta : Pf Γ (tagged 1 a i) 0) (tb : Pf Γ (tagged 1 b j) 0) :
    Pf Γ (scanned true false U T D N z a b) 250 :=
  freeRow (head:=true) nj step lt ta tb

theorem raiseIndex (A : Base Γ) (nl : Pf Γ (number L) 512)
    (p : Pf Γ (successor L N) 0) (step : Pf Γ (successor j i) 0)
    (lt : Pf Γ (.mem j L) 0) : Pf Γ (.mem i N) 4500 := by
  let Q := number L
  let R := successor j i
  let S := HF.Formula.mem j L
  let k := Force.comp (Force.addContext Γ Q)
    (Force.comp (Force.addContext (Q::Γ) R) (Force.addContext (R::Q::Γ) S))
  have C := A.map k
  have b := DecoderArithmetic.Unpair.successorBelow C.facts.data
    (MP.Witness.Reach.Grow.comparisons C) (x:=j) (a:=i) (y:=L)
    (AddSeed.get (.tail _ List.mem_cons_self))
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self))) (AddSeed.get List.mem_cons_self)
  have h := b.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have w := ((h.inlineProof (extra R (extra Q lt))).inlineProof (extra Q step)).inlineProof nl
  have a := (AddAdvance.successorTest (Γ:=successor L N :: Γ) (a:=L) (b:=N)
    (AddSeed.get List.mem_cons_self) i).2
  exact pad (ap ((a.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof p) w)
    (by decide)

theorem weakenFree (A : Base Γ) (nl : Pf Γ (number L) 512) (p : Pf Γ (successor L N) 0)
    (nj : Pf Γ (number j) 0) (step : Pf Γ (successor j i) 0) (lt : Pf Γ (.mem j L) 0)
    (ta : Pf Γ (tagged 1 a j) 0) (tb : Pf Γ (tagged 1 b i) 0) :
    Pf Γ (scanned false false U T D N z a b) 4750 := by
  let S := HF.Formula.mem i N
  have b := freeRow (U:=U) (D:=D) (T:=T) (N:=N) (z:=z) (head:=false)
    (extra S nj) (extra S step) (get List.mem_cons_self) (extra S tb) (extra S ta)
  exact b.inlineProof (raiseIndex A nl p step lt)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
