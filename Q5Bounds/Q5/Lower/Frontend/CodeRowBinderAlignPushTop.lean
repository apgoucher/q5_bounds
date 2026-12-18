import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPushRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignHead

/-! # At index zero both stacks return their common head -/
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
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {s' t' : Fin n}

open private Shifted.valueMap from Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignHead

theorem Push.headEq (C : Push Γ U T h s t s' t') (ei : Pf Γ (empty i) 0)
    (ta : Pf Γ (tagged 0 a i) 0) (v : Pf Γ (tripleF T a s' y) 0) :
    Pf Γ (.eq y h) (2^233) := by
  let N := number a
  let V := tripleF T a s' h
  have B := C.map (Force.addContext Γ N)
  have out := Lookup.top B.base B.ground B.paid B.terms B.us' B.head B.left
    (a:=a) (get List.mem_cons_self) (extra N ta) (extra N ei)
  have F := B.map (Force.addContext _ V)
  have k := Rejection.Term.variableUnique (a:=a) (x:=h) F.base F.ground F.terms F.us'
    (get (.tail _ List.mem_cons_self)) (extra V (extra N ta)) (by decide)
    (extra V (extra N v)) (get List.mem_cons_self)
  exact pad ((k.inlineProof out).inlineProof (variableNumber (by decide) ta)) (by decide)

theorem Push.writeTop (C : Push Γ U T h s t s' t') (ei : Pf Γ (empty i) 0)
    (tb : Pf Γ (tagged 0 b i) 0) (q : Pf Γ (.eq y h) (2^233)) :
    Pf Γ (tripleF T b t' y) (2^234) := by
  let N := number b
  let R := tripleF T b t' h
  let P := HF.Formula.eq y h
  have B := C.map (Force.addContext Γ N)
  have out := Lookup.top B.base B.ground B.paid B.terms B.ut' B.head B.right
    (a:=b) (get List.mem_cons_self) (extra N tb) (extra N ei)
  have k := Shifted.valueMap ((C.base.eq.push R).push P) (T:=T) (b:=b) (t:=t') (h:=h)
    (get (.tail _ List.mem_cons_self)) (y:=y) (get List.mem_cons_self)
  exact pad ((k.inlineProof (extra R q)).inlineProof
    (out.inlineProof (variableNumber (by decide) tb))) (by decide)

theorem Push.topPort (C : Push Γ U T h s t s' t') (ei : Pf Γ (empty i) 0) :
    Pf Γ (port 0 0 T s' t' i i) (2^234+18) := by
  refine portIntro (d:=2^234) (by decide) (by decide) ?_
  intro m Δ f e a b y ta tb v
  have H := C.map e
  have z : Pf Δ (empty (f i)) 0 := carry e ei
  exact H.writeTop z tb (H.headEq z ta v)
end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
