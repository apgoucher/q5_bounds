import Q5Bounds.Q5.Lower.Frontend.CodeRowSubstQuantPush
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftLift

/-! # Quantifier comparison for substitution by a vector

A common choice of the quantified element extends aligned stacks
one step. The stored vector and its length are unchanged. The
comparison for the body now works at the successor depth.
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

open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open Alignment (Push)
open Alignment.Lift (Under allLaw someLaw)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open Search.Reflection.Operation.Forward.Joint (adjoinF)

private theorem lives (p : Pf Γ (aligned U T N v z s t) 0) :
    Pf Γ (.mem s U) 8192 ∧ Pf Γ (.mem t U) 8192 := by
  have a₀ := MP.parts p ((alignedSize ..).trans (by decide))
  have a₁ := MP.parts a₀.2.1 a₀.2.2.2
  have a₂ := MP.parts a₁.2.1 a₁.2.2.2
  exact ⟨pad a₁.1 (by decide),pad a₂.1 (by decide)⟩

theorem compareUnder (A : Base Γ) (G : Ground Γ U)
    (add : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0)
    (parent : Pf Γ (aligned U T N v z s t) 0)
    (child : Pf Γ (compare true U T D N v w x y) d) :
    Under Γ U D s t x y (max d (2^232+20286)+10) := by
  intro m Δ f e h s' t' hs left right us' ut'
  have old := carry e parent
  rw [alignedMap] at old
  obtain ⟨us,ut⟩ := lives old
  have u := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at u
  have C : Push Δ (f U) (f T) h (f s) (f t) s' t' :=
    ⟨A.map e,G.map e,DecoderArithmetic.Values.closedMap e add,u,
      us,ut,us',ut',hs,left,right⟩
  have c := carry e child
  rw [compareMap] at c
  exact compareUse c (pushAligned C old (MP.numMap e nz) (carry e step))

theorem stepQuant (hk : k = 9 ∨ k = 10) (A : Base Γ) (G : Ground Γ U)
    (add : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0)
    (na : Pf Γ (number a) 512) (nl : Pf Γ (number l) 512) (nx : Pf Γ (number x) 512)
    (tag : Pf Γ (numeralF l k) 0) (outer : Pf Γ (pairF l x a) 0)
    (nb : Pf Γ (number b) 512) (nr : Pf Γ (number r) 512) (ny : Pf Γ (number y) 512)
    (label : Pf Γ (numeralF r k) 0) (other : Pf Γ (pairF r y b) 0)
    (child : Pf Γ (compare true U T D N v w x y) d) :
    Pf Γ (compare true U T D N v z a b) (max d (2^232)+200000) := by
  refine pad (compareIntro (d:=max (max d (2^232+20286)+10) (2^232) + 100000) ?_) (by omega)
  intro m Δ f e s t p
  obtain ⟨us,ut⟩ := lives p
  have u := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at u
  have c := carry e child
  rw [compareMap] at c
  have lift : Under Δ (f U) (f D) s t (f x) (f y) (max d (2^232+20286)+10) :=
    compareUnder (w:=f w) (A.map e) (G.map e) (DecoderArithmetic.Values.closedMap e add)
      u (MP.numMap e nz) (carry e step) p c
  rcases hk with rfl|rfl
  · exact allLaw (A.map e) (G.map e) us ut
      (MP.numMap e na) (MP.numMap e nl) (MP.numMap e nx)
      (MP.Tag.mapLit e tag) (MP.Tag.mapPair e outer)
      (MP.numMap e nb) (MP.numMap e nr) (MP.numMap e ny)
      (MP.Tag.mapLit e label) (MP.Tag.mapPair e other) lift
  exact someLaw (A.map e) (G.map e) us ut
    (MP.numMap e na) (MP.numMap e nl) (MP.numMap e nx)
    (MP.Tag.mapLit e tag) (MP.Tag.mapPair e outer)
    (MP.numMap e nb) (MP.numMap e nr) (MP.numMap e ny)
    (MP.Tag.mapLit e label) (MP.Tag.mapPair e other) lift

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst
end
