import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftPush
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftLift

/-! # Quantifier rows for both unary scope changes -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get)
open DecoderLookup (orderedDepth entryDepth iffF)
open Source.Forcing.Arithmetic.Test (tagged)
open Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_and Line.rename_comp Line.rename_ex Line.rename_or
  Line.rename_pair Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {i T N a z x U D b s t : Fin n}
    {head formula : Bool}

open Search.Reflection.Operation.Forward.Joint (adjoinF)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open Strong (carry)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
variable {v w l r y : Fin n} {k : Nat}

theorem matchingUnder (A : Base Γ) (G : Ground Γ U)
    (add : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0)
    (parent : Pf Γ (matchingAt head U T N z s t) 0)
    (child : Pf Γ (matching head true U T D N w x y) d) :
    Lift.Under Γ U D s t x y (max d (2^236+192)+10) := by
  intro m Δ f e h s' t' hs left right us' ut'
  have old := carry e parent
  rw [matchingAtMap] at old
  obtain ⟨us,ut,_⟩ := matchingParts old
  have u := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at u
  have C : Push Δ (f U) (f T) h (f s) (f t) s' t' :=
    ⟨A.map e,G.map e,DecoderArithmetic.Values.closedMap e add,u,
      pad us (by decide),pad ut (by decide),us',ut',hs,left,right⟩
  have c := carry e child
  rw [matchingMap] at c
  exact matchingUse c (C.matching (w:=f w) old (MP.numMap e nz) (carry e step))

private theorem stepCost (d h k : Nat) (b : h+240 ≤ k) :
    max (max d (2^236+192)+10) (2^232) + h + 10 ≤ max d (2^236)+k := by omega

theorem matchingQuant (hk : k = 9 ∨ k = 10) (A : Base Γ) (G : Ground Γ U)
    (add : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0)
    (na : Pf Γ (number a) 512) (nl : Pf Γ (number l) 512) (nx : Pf Γ (number x) 512)
    (tag : Pf Γ (numeralF l k) 0) (outer : Pf Γ (pairF l x a) 0)
    (nb : Pf Γ (number b) 512) (nr : Pf Γ (number r) 512) (ny : Pf Γ (number y) 512)
    (label : Pf Γ (numeralF r k) 0) (other : Pf Γ (pairF r y b) 0)
    (child : Pf Γ (matching head true U T D N w x y) d) :
    Pf Γ (matching head true U T D N z a b) (max d (2^236)+120000) := by
  refine pad (matchingIntro (d:=max (max d (2^236+192)+10) (2^232) + 100000)
    ?_) (stepCost _ _ _ (by decide))
  intro m Δ f e s t p
  obtain ⟨us,ut,_⟩ := matchingParts p
  have u := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at u
  have c := carry e child
  rw [matchingMap] at c
  have lift : Lift.Under Δ (f U) (f D) s t (f x) (f y) (max d (2^236+192)+10) :=
    matchingUnder (w:=f w) (A.map e) (G.map e) (DecoderArithmetic.Values.closedMap e add)
    u (MP.numMap e nz) (carry e step) p c
  rcases hk with rfl|rfl
  · exact Lift.allLaw (A.map e) (G.map e) (pad us (by decide)) (pad ut (by decide))
      (MP.numMap e na) (MP.numMap e nl) (MP.numMap e nx)
      (MP.Tag.mapLit e tag) (MP.Tag.mapPair e outer)
      (MP.numMap e nb) (MP.numMap e nr) (MP.numMap e ny)
      (MP.Tag.mapLit e label) (MP.Tag.mapPair e other) lift
  exact Lift.someLaw (A.map e) (G.map e) (pad us (by decide)) (pad ut (by decide))
    (MP.numMap e na) (MP.numMap e nl) (MP.numMap e nx)
    (MP.Tag.mapLit e tag) (MP.Tag.mapPair e outer)
    (MP.numMap e nb) (MP.numMap e nr) (MP.numMap e ny)
    (MP.Tag.mapLit e label) (MP.Tag.mapPair e other) lift

theorem scannedQuant (hk : k = 9 ∨ k = 10) (A : Base Γ) (G : Ground Γ U)
    (add : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0)
    (na : Pf Γ (number a) 512) (nl : Pf Γ (number l) 512) (nx : Pf Γ (number x) 512)
    (tag : Pf Γ (numeralF l k) 0) (outer : Pf Γ (pairF l x a) 0)
    (nb : Pf Γ (number b) 512) (nr : Pf Γ (number r) 512) (ny : Pf Γ (number y) 512)
    (label : Pf Γ (numeralF r k) 0) (other : Pf Γ (pairF r y b) 0)
    (child : Pf Γ (scanned head true U T D N w x y) d) :
    Pf Γ (scanned head true U T D N z a b) (max d (2^236)+120000) := by
  cases head
  · exact matchingQuant (head:=false) hk A G add terms nz step nb nr ny label other
      na nl nx tag outer child
  exact matchingQuant (head:=true) hk A G add terms nz step na nl nx tag outer
    nb nr ny label other child

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
