import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflQuantBound
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflAtom

/-! # Keeping the substituting term fixed across a new binder

The term's depth-zero comparison relates any two assignments which
agree on free variables. A stack and its one-element extension are
such a pair. Existence in the old stack then lets us move each output
of the new stack back to the old one. No such premise is needed for
a vacuous variable.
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

def Stationary (Γ : List (HF.Formula n)) (insert : Bool) (U T D x : Fin n) : Prop :=
  insert = true → ∃ o, Pf Γ (empty o) 0 ∧ Pf Γ (number x) 512 ∧
    Pf Γ (row false false U T D x o x x) 0

theorem Stationary.map (H : Stationary Γ insert U T D x) (e : Force.extend g Γ Δ) :
    Stationary Δ insert (g U) (g T) (g D) (g x) := by
  intro h
  obtain ⟨o,zero,nx,c⟩ := H h
  have r := carry e c
  rw [rowMap] at r
  exact ⟨g o,carry e zero,MP.numMap e nx,r⟩

theorem Stationary.drop (H : Stationary Γ true U T D x) (C : Push Γ U T h s t s' t')
    (paid : Order.closed n Term.law ∈ Γ) :
    Pf Γ (equalAt T t' t x x) (2^232+4096) := by
  obtain ⟨o,zero,nx,c⟩ := H rfl
  have fr : Pf Γ (free T t' t) (2^231+74) := by
    refine freeBy C.base C.ground C.terms C.ut' C.ut ?_
    intro m Δ f e i a ni ta
    have k := C.map e
    intro m' Θ g ext u
    exact Vac.explicitTail k.base k.ground (pad k.right (by decide)) k.paid ni ta ext u
  have u : Pf Γ (hole false T t' t o x) 2 :=
    (get (Γ:=.bot :: Γ) (p:=.bot) (d:=0) List.mem_cons_self).impI.enlarge
      (of_decide_eq_true rfl) le_rfl
  have q := zeroAlign zero C.ut' C.ut fr u
  have a := rowUse c q
  exact (convert C.base C.ground paid C.terms C.ut' C.ut nx nx a).1

theorem extendInserted (C : Push Γ U T h s t s' t')
    (p : Pf Γ (hole true T s t z x) 96)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0)
    (arg : Pf Γ (equalAt T t' t x x) (2^232+4096)) :
    Pf Γ (hole true T s' t' w x) (2^232+14136) := by
  refine withTagZero (P:=hole true T s' t' w x) (d:=2^232+4136) C.base
    nz ((holeSize ..).trans (by decide)) ?_
  intro m Δ f e c nc tc
  rw [holeMap]
  refine holeIntro (d:=2^232+4128) ?_
  intro k Θ g ext b _ tb
  have j := Force.comp e ext
  have F := C.map j
  have d := MP.Tag.mapTag ext tc
  have z' := carry j p
  have r := carry j arg
  rw [holeMap] at z'
  rw [equalMap] at r
  have next : Pf Θ (successor (g (f z)) (g (f w))) 0 := carry j step
  let Z := number (g (f z))
  have J := Force.addContext Θ Z
  have l : Term.SameLookup (Z::Θ) (g (f s')) (g (f s)) b (g c) :=
    Unary.Lookup.boundTail (F.base.map J) (F.ground.map J) (extra Z (pad F.left (by decide)))
      (.tail _ F.paid) (get List.mem_cons_self) (extra Z next) (extra Z tb) (extra Z d)
  have L := (F.map J).dropVal (by decide) (extra Z tb) (extra Z d) l
  have q : Pf Θ Z 512 := MP.numMap (f:=g ∘ f) j nz
  exact shiftSame (atHole z' (MP.numMap ext nc) d)
    (pad (L.inlineProof q) (by decide)) r

theorem extendHole (C : Push Γ U T h s t s' t') (paid : Order.closed n Term.law ∈ Γ)
    (H : Stationary Γ insert U T D x) (p : Pf Γ (hole insert T s t z x) 96)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0) :
    Pf Γ (hole insert T s' t' w x) (2^232+14136) := by
  cases insert
  · change Pf Γ (.imp .bot .bot) _ at p ⊢
    exact pad p (by decide)
  exact extendInserted C p nz step (H.drop C paid)

theorem extendAligned (C : Push Γ U T h s t s' t') (paid : Order.closed n Term.law ∈ Γ)
    (H : Stationary Γ insert U T D x) (p : Pf Γ (aligned insert U T x z s t) 0)
    (nz : Pf Γ (number z) 512) (step : Pf Γ (successor z w) 0) :
    Pf Γ (aligned insert U T x w s' t') (2^232+20310) := by
  obtain ⟨_,_,fr,bd,hd⟩ := unpack p
  have f := extendFree C fr
  have b := extendBound C bd nz step
  have r := extendHole C paid H hd nz step
  have out := (done C.us').and ((done C.ut').and ((done f).and ((done b).and (done r))))
  exact out (fit ((alignedSize ..).trans (by decide)))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
