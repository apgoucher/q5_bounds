import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflRows
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflStep
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPushRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPushCut
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignUse

/-! # Extending the common free and bound slots by a new stack head -/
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

theorem shiftSame (p : Pf Γ (same T s t a b) d)
    (l : Pf Γ (equalAt T s' s i a) e) (r : Pf Γ (equalAt T t' t j b) e) :
    Pf Γ (same T s' t' i j) (max d e+32) := by
  refine sameIntro (d:=max d e+20) ?_
  intro m Δ g ext u v pu pv
  have pl := carry ext l
  have pr := carry ext r
  have q := carry ext p
  rw [equalMap] at pl pr
  rw [sameMap] at q
  exact pad (sameUse q (equalUse pl pu) (equalUse pr pv)) (by omega)

theorem extendFree (C : Push Γ U T h s t s' t') (p : Pf Γ (free T s t) 72) :
    Pf Γ (free T s' t') (2^232+46) := by
  refine freeIntro (d:=2^232+32) ?_
  intro m Δ f e i a ni na tag
  have F := C.map e
  have q := carry e p
  rw [freeMap] at q
  have l : Term.SameLookup Δ (f s') (f s) a a := Vac.explicitTail F.base F.ground (pad F.left (by decide)) F.paid ni tag
  have r : Term.SameLookup Δ (f t') (f t) a a := Vac.explicitTail F.base F.ground (pad F.right (by decide)) F.paid ni tag
  have t := readAgree F.base F.ground F.terms F.ut' F.ut (by decide) tag tag r
  exact shiftSame (atFree q ni na tag) (F.dropVal (by decide) tag tag l) t

theorem extendPred (C : Push Γ U T h s t s' t') (p : Pf Γ (bound T s t z) 96)
    (ni : Pf Γ (number i) 0) (step : Pf Γ (successor i j) 0) (lt : Pf Γ (.mem i z) 0)
    (tag : Pf Γ (tagged 0 a j) 0) :
    Pf Γ (same T s' t' a a) (2^232+10032) := by
  refine withTagZero (P:=same T s' t' a a) (d:=2^232+32) C.base
    (pad ni (by decide)) ((sameSize ..).le.trans (by decide)) ?_
  intro m Δ f e c nc tc
  rw [sameMap]
  have F := C.map e
  have q := carry e p
  rw [boundMap] at q
  have ta := MP.Tag.mapTag e tag
  have n := MP.numMap e ni
  have u : Pf Δ (successor (f i) (f j)) 0 := carry e step
  have l : Term.SameLookup Δ (f s') (f s) (f a) c := Unary.Lookup.boundTail F.base F.ground (pad F.left (by decide)) F.paid n u ta tc
  have r : Term.SameLookup Δ (f t') (f t) (f a) c := Unary.Lookup.boundTail F.base F.ground (pad F.right (by decide)) F.paid n u ta tc
  have t := readAgree F.base F.ground F.terms F.ut' F.ut (by decide) ta tc r
  exact shiftSame (atBound q (carry e lt) nc tc) (F.dropVal (by decide) ta tc l) t

theorem extendHead (C : Push Γ U T h s t s' t')
    (zero : Pf Γ (empty i) 0) (na : Pf Γ (number a) 0) (tag : Pf Γ (tagged 0 a i) 0) :
    Pf Γ (same T s' t' a a) (2^232+32) := by
  have rule : Head := by
    intro m Θ U T v t s a z A G paid terms live head stack na tag zero
    exact Unary.Lookup.top A G paid terms live head stack na tag zero
  refine sameIntro (d:=2^232+20) ?_
  intro m Δ g e u v pu pv
  have F := C.map e
  have t := MP.Tag.mapTag e tag
  have n := MP.numMap e na
  have o := carry e zero
  have l := headValue rule F.base F.ground F.paid F.terms F.us' F.head
    (pad F.left (by decide)) n t o pu
  have r := headValue rule F.base F.ground F.paid F.terms F.ut' F.head
    (pad F.right (by decide)) n t o pv
  exact pad (Order.AtRank.trans (by decide) F.base.eq l
    (Order.AtRank.symm (by decide) F.base.eq r)) (by decide)

theorem extendAt (C : Push Γ U T h s t s' t') (p : Pf Γ (bound T s t z) 96)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0) (lt : Pf Γ (.mem i w) 0)
    (na : Pf Γ (number a) 0) (tag : Pf Γ (tagged 0 a i) 0) :
    Pf Γ (same T s' t' a a) (2^232+10032+2^222) := by
  let E := empty i
  have ext := Force.addContext Γ E
  have j := extendHead (i:=i) (C.map ext) (get List.mem_cons_self) (extra E na) (extra E tag)
  refine belowCases (P:=same T s' t' a a) (d:=2^232+10032) C.base C.ground nz step lt
    ((sameSize ..).le.trans (by decide)) (pad j (by decide)) ?_
  intro Δ e ni st below
  have r := carry e p
  rw [boundMap] at r
  rw [sameMap]
  exact extendPred (C.map e) r ni st below (MP.Tag.mapTag e tag)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
