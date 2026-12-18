import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflQuantHole
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftLift

/-! # The two quantified substitution rows

At each common fresh head, the parent alignment advances by one
depth and satisfies the body comparison. This is uniform both in
the future context and in the two concrete stack addresses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {A B C L M s z b τ : Fin n} {insert form : Bool}
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open Unary.Alignment (equalAt equalMap equalUse Push readAgree belowCases withTagZero)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {h w s' t' : Fin n}

open Unary.Alignment.Lift (Under allLaw someLaw)
variable {l : Fin n} {op : Nat}

theorem alignedUnder (A : Base Γ) (G : Ground Γ U)
    (add : Order.closed n adjoinF ∈ Γ) (paid : Order.closed n Term.law ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (stationary : Stationary Γ insert U T D x)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0)
    (parent : Pf Γ (aligned insert U T x z s t) 0)
    (child : Pf Γ (row insert true U T D x w i j) d) :
    Under Γ U D s t i j (max d (2^232+20310)+10) := by
  intro m Δ f e h s' t' hs left right us' ut'
  have old := carry e parent
  rw [alignedMap] at old
  obtain ⟨us,ut,_⟩ := unpack old
  have u := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at u
  have C : Push Δ (f U) (f T) h (f s) (f t) s' t' :=
    ⟨A.map e,G.map e,DecoderArithmetic.Values.closedMap e add,u,
      pad us (by decide),pad ut (by decide),us',ut',hs,left,right⟩
  have c := carry e child
  rw [rowMap] at c
  have r := extendAligned (w:=f w) C (DecoderArithmetic.Values.closedMap e paid)
    (stationary.map e) old (MP.numMap e nz) (carry e step)
  exact rowUse c r

theorem stepQuant (hk : op = 9 ∨ op = 10) (A : Base Γ) (G : Ground Γ U)
    (add : Order.closed n adjoinF ∈ Γ) (paid : Order.closed n Term.law ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (stationary : Stationary Γ insert U T D x)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0)
    (na : Pf Γ (number a) 512) (nl : Pf Γ (number l) 512) (ni : Pf Γ (number i) 512)
    (tag : Pf Γ (numeralF l op) 0) (outer : Pf Γ (pairF l i a) 0)
    (nb : Pf Γ (number b) 512) (nr : Pf Γ (number r) 512) (nj : Pf Γ (number j) 512)
    (label : Pf Γ (numeralF r op) 0) (other : Pf Γ (pairF r j b) 0)
    (child : Pf Γ (row insert true U T D x w i j) d) :
    Pf Γ (row insert true U T D x z a b) (max d (2^232)+200000) := by
  refine pad (rowIntro (d:=max (max d (2^232+20310)+10) (2^232) + 100000) ?_) (by omega)
  intro m Δ f e s t p
  obtain ⟨us,ut,_⟩ := unpack p
  have u := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at u
  have c := carry e child
  rw [rowMap] at c
  have lifted : Under Δ (f U) (f D) s t (f i) (f j) (max d (2^232+20310)+10) :=
    alignedUnder (w:=f w) (A.map e) (G.map e) (DecoderArithmetic.Values.closedMap e add)
    (DecoderArithmetic.Values.closedMap e paid) u (stationary.map e) (MP.numMap e nz)
    (carry e step) p c
  rcases hk with rfl|rfl
  · exact allLaw (A.map e) (G.map e) (pad us (by decide)) (pad ut (by decide))
      (MP.numMap e na) (MP.numMap e nl) (MP.numMap e ni) (mapLit e tag) (mapPair e outer)
      (MP.numMap e nb) (MP.numMap e nr) (MP.numMap e nj) (mapLit e label) (mapPair e other) lifted
  exact someLaw (A.map e) (G.map e) (pad us (by decide)) (pad ut (by decide))
    (MP.numMap e na) (MP.numMap e nl) (MP.numMap e ni) (mapLit e tag) (mapPair e outer)
    (MP.numMap e nb) (MP.numMap e nr) (MP.numMap e nj) (mapLit e label) (mapPair e other) lifted

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
