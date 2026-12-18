import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPushTop
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPushCut
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignUse

/-! # Preserving the bound band when both stacks are extended

Choose a code for the predecessor just once. The two tail equations and
the old comparison at that code deliver the value in the new right stack.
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
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {s' t' : Fin n}

theorem Push.predPort (C : Push Γ U T h s t s' t')
    (p : Pf Γ (port 0 0 T s t i i) 60) (ni : Pf Γ (number i) 0)
    (step : Pf Γ (successor i j) 0) : Pf Γ (port 0 0 T s' t' j j) (2^234) := by
  refine pad (withTagZero (P:=port 0 0 T s' t' j j) (d:=2^233+18) C.base
    (pad ni (by decide)) ((portDepth (k:=0) (k':=0) (by decide) (by decide) _ _ _ _ _).trans (by decide)) ?_) (by decide)
  intro m Δ f e c _ tc
  rw [portMap]
  refine portIntro (d:=2^233) (by decide) (by decide) ?_
  intro l Θ g r a b x ta tb v
  have k := Force.comp e r
  have F := C.map k
  have d := MP.Tag.mapTag r tc
  have n := MP.numMap k ni
  have u : Pf Θ (successor (g (f i)) (g (f j))) 0 := carry k step
  have left : Rejection.Term.SameLookup Θ (g (f s')) (g (f s)) a (g c) :=
    Lookup.boundTail F.base F.ground (pad F.left (by decide)) F.paid n u ta d
  have right : Rejection.Term.SameLookup Θ (g (f t')) (g (f t)) b (g c) :=
    Lookup.boundTail F.base F.ground (pad F.right (by decide)) F.paid n u tb d
  have mid := carry k p
  rw [portMap] at mid
  have a' := equalUse (F.dropVal (by decide) ta d left) v
  have b' := equalUse (portUse (by decide) (by decide) mid d d) a'
  exact pad (equalUse (F.liftVal (by decide) tb d right) b') (by decide)

theorem Push.transferAt (C : Push Γ U T h s t s' t')
    (u : Pf Γ (oldBound T s t z) 0) (nz : Pf Γ (number z) 512)
    (step : Pf Γ (successor z w) 0) (lt : Pf Γ (.mem i w) 0) :
    Pf Γ (port 0 0 T s' t' i i) (2^235) := by
  have a := C.map (Force.addContext Γ (empty i))
  have o := a.topPort (i:=i) (get List.mem_cons_self)
  refine pad (belowCases (P:=port 0 0 T s' t' i i) (d:=2^234+18) C.base C.ground nz step lt
    ((portDepth (k:=0) (k':=0) (by decide) (by decide) _ _ _ _ _).trans (by decide)) o ?_) (by decide)
  intro Δ f nj st below
  have v := carry f u
  rw [boundMap] at v
  rw [portMap]
  exact pad ((C.map f).predPort (oldBoundUse v below) nj st) (by decide)

theorem Push.transfer (C : Push Γ U T h s t s' t')
    (u : Pf Γ (oldBound T s t z) 0) (nz : Pf Γ (number z) 512)
    (step : Pf Γ (successor z w) 0) : Pf Γ (oldBound T s' t' w) (2^236) := by
  let P := HF.Formula.mem 0 w.succ
  have e := bind Γ P
  have p := carry e u
  rw [boundMap] at p
  have small := matchSize U T z w s' t'
  simp only [matchAt,depth_and] at small
  have r := (C.map e).transferAt (w:=w.succ) (i:=0) p (MP.numMap e nz)
    (carry e step) (get List.mem_cons_self)
  exact pad (Fits.all (Fits.imp (done r))
    (show depth (oldBound T s' t' w) ≤ 2^245 by omega)) (by decide)
end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
