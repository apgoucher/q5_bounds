import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignConsumer
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftValue
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftTransport

/-! # Internal evaluation at a marked assignment

The transferred value can be picked independently of the term lookup.
Uniqueness then identifies that witness with the value returned by the
actual instruction, even when the term has several lookup certificates.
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

theorem Shifted.output (F : Shifted Γ U T t h s N)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (head : Pf Γ (.mem h U) 0) (ni : Pf Γ (number i) 512)
    (tag : Pf Γ (tagged 1 a i) 0) (lt : Pf Γ (.mem i N) 2048)
    (v : Pf Γ (tripleF T a s y) 0) : Pf Γ (shiftValue T t h i y) (2^237) := by
  refine pad (withShift (Q:=shiftValue T t h i y) (d:=2^236+10000)
    F.base F.ground paid F.terms F.live (pad head (by decide)) ni
    ((shiftTight ..).trans (by decide)) ?_) (by decide)
  intro m Δ f j x l w
  have e := (F.map j).read (MP.numMap j ni) (MP.Tag.mapTag j tag) (carry j lt) w
    (pad l (by decide)) (carry j v)
  rw [shiftValueMap]
  let R := HF.Formula.eq (f y) x
  have E := (F.base.eq.map j).push R
  have z := transport (x:=f y) E (pad (Order.AtRank.refl (by decide) E (f i)) (by decide))
    (get List.mem_cons_self) (extra R w)
  exact z.inlineProof e

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
