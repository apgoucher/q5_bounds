import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflPush

/-! # The bound-variable component under a binder

We split a code into zero or a successor by a separate arithmetic
derivation. Cutting its result into the semantic proof charges the
larger of their two heights, plus the cost of the cut.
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

open Unary.Alignment (takeBoth indexNumber belowPred)
open DecoderArithmetic.Commutative (pred decompose casesF)

private theorem earlierSlot (C : Push Γ U T h s t s' t') (p : Pf Γ (bound T s t z) 96)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0) (lt : Pf Γ (.mem i w) 0)
    (tag : Pf Γ (tagged 0 a i) 0) :
    Move Γ (pred i) (same T s' t' a a) (2^232+20134) := by
  intro small sq
  let R := pred i
  refine Recognize.close small sq ?_
  refine takeBoth (Q:=same T s' t' a a) (d:=2^232+20032) (e:=0)
    (get List.mem_cons_self) (small.trans (by decide)) sq ?_
  intro Δ f nj st
  have e := Force.comp (Force.addContext Γ R) f
  let B := HF.Formula.mem 0 z.succ
  have v := belowPred (C.ground.map e) (MP.numMap e nz) (w:=w.succ) (carry e step)
    (i:=i.succ) (carry e lt) st
  have j := Force.comp e (Force.addContext Δ B)
  have r := carry j p
  rw [boundMap] at r
  rw [sameMap]
  have u := extendPred (C.map j) r (extra B nj) (extra B st)
    (get List.mem_cons_self) (MP.Tag.mapTag j tag)
  exact u.inlineProof v

private theorem extendSlot (C : Push Γ U T h s t s' t') (p : Pf Γ (bound T s t z) 96)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0) (lt : Pf Γ (.mem i w) 0)
    (na : Pf Γ (number a) 0) (tag : Pf Γ (tagged 0 a i) 0) :
    Pf Γ (same T s' t' a a) (2^232+20200) := by
  let N := number i
  have F := (C.base.map (Force.addContext Γ N)).facts
  have r := decompose (x:=i) F.data F.compare F.left F.addInd F.ind
    (AddSeed.get List.mem_cons_self)
  have cases := (r.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof
    (indexNumber C.ground nz step lt)
  have head : Move Γ (empty i) (same T s' t' a a) (2^232+34) := by
    intro a b
    let E := empty i
    exact Recognize.close a b (extendHead (i:=i) (C.map (Force.addContext Γ E))
      (get List.mem_cons_self) (extra E na) (extra E tag))
  have z := Move.split head (earlierSlot C p nz step lt tag) (of_decide_eq_true rfl)
    ((sameSize ..).le.trans (by decide))
  exact pad (ap z cases) (by decide)

theorem extendBound (C : Push Γ U T h s t s' t') (p : Pf Γ (bound T s t z) 96)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0) :
    Pf Γ (bound T s' t' w) (2^232+20214) := by
  let P := HF.Formula.mem 0 w.succ
  let Q := number (0 : Fin (n+2))
  let R := tagged 0 (0 : Fin (n+2)) 1
  let H := P :: Γ.map (rename Fin.succ)
  let K := Q :: H.map (rename Fin.succ)
  have e := Force.comp (Strong.bind Γ P) (Force.comp (Strong.bind H Q) (Force.addContext K R))
  have l : Pf (R::K) (.mem 1 w.succ.succ) 0 :=
    extra R (Strong.raise Q (get (Γ:=H) (p:=P) List.mem_cons_self))
  have r := carry e p
  rw [boundMap] at r
  have v : Pf (R::K) (successor z.succ.succ w.succ.succ) 0 := carry e step
  have u := extendSlot (C.map e) r (MP.numMap e nz) v l
    (get (p:=Q) (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have sz := tagSmall 0 (by decide) (0 : Fin (n+2)) 1
  apply u.impI.impI.allI.impI.allI.enlarge _ le_rfl
  simp only [price,P,Q,R,depth,max_le_iff,DecoderLookup.numberDepth,sameSize,Strong.K]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
