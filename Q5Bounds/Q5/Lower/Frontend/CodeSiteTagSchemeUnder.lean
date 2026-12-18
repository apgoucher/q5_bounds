import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeWindow
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagUnwrap

/-! # An open transfer under a fresh pair of stacks -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}

open Probe.Logic.Special.Alignment (extendBound shiftSame)
open Unary.Alignment (Push readAgree withTagZero takeBoth)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic.Commutative (pred decompose casesF)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {s' t' c L R : Fin n}

open Unary.Alignment.Lift (Under allLaw)
open MP.Tag (mapLit mapPair)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}

theorem pushUnder (u : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (nw : Pf Γ (number w) 0) (step : Pf Γ (successor z w) 0)
    (parent : Pf Γ (agrees k (S 2) (S 4) s t z) 0)
    (child : Pf Γ (body k (S 2) (S 4) (S 3) w i j) d) :
    Under Γ (S 2) (S 3) s t i j (max d (2^233+5500)+10) := by
  intro m Δ f e h s' t' hs left right us' ut'
  have old := carry e parent
  rw [agreesMap] at old
  obtain ⟨us,ut,p⟩ := unpack old
  let a := u.map e
  have C : Push Δ (f (S 2)) (f (S 4)) h (f s) (f t) s' t' :=
    ⟨a.basis,a.ground,a.laws _ paid,pad a.terms (by decide),
      pad us (by decide),pad ut (by decide),us',ut',hs,left,right⟩
  have c := carry e child
  rw [bodyMap] at c
  have r := pushWindow (w:=f w) C p (MP.numMap e nw) (carry e step)
  have l : Pf Δ (agrees k (f (S 2)) (f (S 4)) s' t' (f w)) (2^233+5500) := by
    have v := (DecoderArithmetic.done us').and
      ((DecoderArithmetic.done ut').and (DecoderArithmetic.done r))
    exact pad (v (fit ((agreesSize ..).trans (by decide)))) (by decide)
  exact bodyUse c l

theorem stepQuant (u : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (nw : Pf Γ (number w) 0) (step : Pf Γ (successor z w) 0)
    (na : Pf Γ (number a) 512) (nh : Pf Γ (number h) 512) (ni : Pf Γ (number i) 512)
    (tag : Pf Γ (numeralF h 9) 0) (outer : Pf Γ (pairF h i a) 0)
    (nb : Pf Γ (number b) 512) (nj : Pf Γ (number j) 512)
    (other : Pf Γ (pairF h j b) 0)
    (child : Pf Γ (body k (S 2) (S 4) (S 3) w i j) d) :
    Pf Γ (body k (S 2) (S 4) (S 3) z a b) (max d (2^233)+200000) := by
  refine pad (bodyIntro (d:=max (max d (2^233+5500)+10) (2^232)+100000) ?_) (by omega)
  intro m Δ f e s t p
  obtain ⟨us,ut,_⟩ := unpack p
  have c := carry e child
  rw [bodyMap] at c
  let g := u.map e
  have v : Under Δ (f (S 2)) (f (S 3)) s t (f i) (f j) (max d (2^233+5500)+10) :=
    pushUnder (z:=f z) g paid (MP.numMap e nw) (carry e step) p c
  exact allLaw g.basis g.ground (pad us (by decide)) (pad ut (by decide))
    (MP.numMap e na) (MP.numMap e nh) (MP.numMap e ni) (mapLit e tag) (mapPair e outer)
    (MP.numMap e nb) (MP.numMap e nh) (MP.numMap e nj) (mapLit e tag) (mapPair e other) v

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
