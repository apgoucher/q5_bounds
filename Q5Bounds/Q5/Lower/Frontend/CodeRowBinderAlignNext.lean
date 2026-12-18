import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftBuild

/-! # Choosing a marked assignment long enough for all active free variables -/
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
open DecoderArithmetic.Values (closedMap)

theorem withNextShift (A : Base Γ) (G : Ground Γ U)
    (paid : Order.closed n Rejection.Term.law ∈ Γ)
    (sep : Order.closed n (RawSeparate.sepF assignTest) ∈ Γ)
    (add : Order.closed n adjoinF ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem t U) 8192) (head : Pf Γ (.mem h U) 0)
    (ni : Pf Γ (number L) 512) (sz : depth P ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ s N, Pf Δ (successor (f L) N) 0 →
      Shifted Δ (f U) (f T) (f t) (f h) s N → Pf Δ (rename f P) d) :
    Pf Γ P (max (2^238) d + 3000) := by
  have v := DecoderArithmetic.Values.successorAt (x:=L)
    (A.map (Force.addContext Γ (number L))).facts.data (AddSeed.get List.mem_cons_self)
  have z := (v.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof ni
  refine pad (takeBoth (Q:=P) (d:=max (2^238) (348+d) + 300) z
    (of_decide_eq_true rfl) (sz.trans (by decide)) ?_) (by omega)
  intro Δ j nN sn
  have book := carry j terms
  rw [Line.rename_comp,SetArithmetic.two_map] at book
  have y := buildAssignment (A.map j) (G.map j) (closedMap j paid)
    (closedMap j sep) (closedMap j add) book (carry j live)
    (pad (carry j head) (by decide)) (pad nN (by decide))
  refine splitAssignment (d:=348+d) (P:=rename Fin.succ P) y (by rwa [depth_rename]) ?_
  intro m Θ g e s us mark graph
  let R := (Lookup.pair s).imp .bot
  have k := Force.comp j e
  have q := Force.comp e (Force.addContext Θ R)
  have l := Force.comp j q
  have tt := carry l terms
  rw [Line.rename_comp,SetArithmetic.two_map] at tt
  have F : Shifted (R::Θ) (g U.succ) (g T.succ) (g t.succ) (g h.succ) s (g 0) :=
    ⟨A.map l,G.map l,closedMap l add,tt,carry l live,extra R us,
      extra R graph,get List.mem_cons_self⟩
  have b := body l s (g 0) (carry q sn) F
  rw [Line.rename_comp]
  exact b.inlineProof (markedNotPair (A.map k).facts.data.basis.env mark)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
