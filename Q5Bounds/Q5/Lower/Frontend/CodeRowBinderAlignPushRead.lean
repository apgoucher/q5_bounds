import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPush
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupFree

/-! # Reading variable values through common stack extensions -/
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

open Rejection.Term (SameLookup transferRaw)
variable {k : Nat}

theorem variableNumber (hk : k ≤ 1) (h : Pf Γ (tagged k c i) 0) :
    Pf Γ (number c) 2200 := by
  refine pad (MP.Tag.openTag (p:=number c) (e:=2100) (by omega) h
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ g j t _ q
  have u := MP.Witness.Reach.Grow.outputGuard (Γ:=pairF t (g i) (g c) :: Δ)
    (x:=t) (y:=g i) (z:=g c) (AddSeed.get List.mem_cons_self)
  exact pad ((u.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof q) (by decide)

theorem readAgree (A : Base Γ) (G : Ground Γ U)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (us : Pf Γ (.mem s U) 8192) (ut : Pf Γ (.mem t U) 8192)
    (hk : k ≤ 1) (ta : Pf Γ (tagged k a i) 0) (tb : Pf Γ (tagged k b j) 0)
    (r : SameLookup Γ s t a b) : Pf Γ (equalAt T s t a b) (2^232) := by
  let A₁ := number a
  let A₂ := number b
  have e := Force.comp (Force.addContext Γ A₁) (Force.addContext (A₁ :: Γ) A₂)
  have t := transferRaw (Γ:=A₂::A₁::Γ) (U:=U) (T:=T) (σ:=s) (τ:=t) (a:=a) (b:=b) (i:=k) (j:=k) (u:=i) (v:=j) (A.map e) (G.map e) (extra A₂ (extra A₁ terms))
    (extra A₂ (extra A₁ us)) (extra A₂ (extra A₁ ut)) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (extra A₂ (extra A₁ ta)) (extra A₂ (extra A₁ tb)) hk hk
    (SameLookup.map r e)
  exact pad ((t.inlineProof (extra A₁ (variableNumber hk tb))).inlineProof (variableNumber hk ta))
    (by decide)

theorem Push.dropVal (C : Push Γ U T h s t s' t') (hk : k ≤ 1)
    (ta : Pf Γ (tagged k a i) 0) (tb : Pf Γ (tagged k b j) 0) (r : SameLookup Γ s' s a b) :
    Pf Γ (equalAt T s' s a b) (2^232) :=
  readAgree C.base C.ground C.terms C.us' C.us hk ta tb r

theorem Push.liftVal (C : Push Γ U T h s t s' t') (hk : k ≤ 1)
    (ta : Pf Γ (tagged k a i) 0) (tb : Pf Γ (tagged k b j) 0) (r : SameLookup Γ t' t a b) :
    Pf Γ (equalAt T t t' b a) (2^232) := by
  refine readAgree C.base C.ground C.terms C.ut C.ut' hk tb ta ?_
  intro m Δ f e x
  exact (r e x).symm

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
