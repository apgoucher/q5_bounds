import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupBound
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupTop
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPort
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftTagged

/-! # Two extensions by a common bound value -/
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

structure Push (Γ : List (HF.Formula n)) (U T h s t s' t' : Fin n) : Prop where
  base : Base Γ
  ground : Ground Γ U
  paid : Order.closed n adjoinF ∈ Γ
  terms : Pf Γ (rename (two U T) Line.termsF) 8192
  us : Pf Γ (.mem s U) 8192
  ut : Pf Γ (.mem t U) 8192
  us' : Pf Γ (.mem s' U) 8192
  ut' : Pf Γ (.mem t' U) 8192
  head : Pf Γ (.mem h U) 0
  left : Pf Γ (ordered h s s') 0
  right : Pf Γ (ordered h t t') 0

theorem Push.map (v : Push Γ U T h s t s' t') (j : Force.extend f Γ Δ) :
    Push Δ (f U) (f T) (f h) (f s) (f t) (f s') (f t') := by
  have a := carry j v.terms
  rw [Line.rename_comp,SetArithmetic.two_map] at a
  have b := carry j v.left
  have c := carry j v.right
  rw [Order.renameOrdered] at b c
  exact ⟨v.base.map j, v.ground.map j, DecoderArithmetic.Values.closedMap j v.paid,
    a, carry j v.us, carry j v.ut, carry j v.us', carry j v.ut', carry j v.head, b, c⟩

open private pair from Q5Bounds.Q5.Lower.Frontend.CodeRowShiftTagged

theorem withTagZero (A : Base Γ) (ni : Pf Γ (number i) 512) (sm : depth P ≤ 2000)
    (go : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
       Force.extend f Γ Δ → ∀ a, Pf Δ (number a) 0 → Pf Δ (tagged 0 a (f i)) 0 →
       Pf Δ (rename f P) d) : Pf Γ P (d+10000) := by
  have o := (DecoderArithmetic.Values.zero A.facts.data).enlarge
    (show AddSeed.K ≤ Strong.K by decide) le_rfl
  refine pad (takeBoth (Q:=P) (d:=d+7000) o (of_decide_eq_true rfl) sm ?_) (by omega)
  intro Δ j no eo
  have h := pair (A.map j) (pad no (by decide)) (MP.numMap j ni)
  refine pad (takeBoth (Q:=rename Fin.succ P) (d:=d+100) h
    (by rw [depth_ex,depth_and,MP.Tag.size,DecoderLookup.numberDepth]; decide)
    (by rwa [depth_rename]) ?_) (by omega)
  intro Ξ e na pa
  have u : Pf Ξ (numeralF (Fin.succ (0 : Fin (n+1))) 0) 0 := by
    rw [numeralF]
    exact carry e eo
  have tag := Rejection.Gate.taggedAt (k:=0) (t:=Fin.succ (0 : Fin (n+1))) (by decide) u pa
  let B := tagged 0 0 ((Fin.succ ∘ Fin.succ) i)
  have y := go (Force.comp j (Force.comp e (Force.addContext Ξ B))) 0
    (extra B na) (get List.mem_cons_self)
  rw [Line.rename_comp]
  exact pad (y.inlineProof tag) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
