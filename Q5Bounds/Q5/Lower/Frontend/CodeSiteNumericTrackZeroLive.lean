import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastGuardDrop
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermInduct
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPush

/-! # Every tracked index has a live term result -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra fit room)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename depth_and depth_ex)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Witness.Reach (Base)
open Row.MP (sat satDepth satMap)
open Row.Rejection.Trail (Fits done)
open HistoryAgreement.Graph (Ground)
open private Line.rename_comp Line.rename_number Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {N H U D a b u v w t i j x y z o p q σ : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Source.Forcing.Arithmetic.Test (tagged)
open GuardRewrite (Bi)
open Row.MP.Tag (mapPair mapTag mapLit)
open Row.Rejection.Term (tripleMap)
open Least (someIn)
variable {τ T h c l r R Y Z E : Fin n}

open private Row.Rejection.Term.Context Row.Rejection.Term.Context.mk Row.Rejection.Term.Context.fromTriple
  from Q5Bounds.Q5.Lower.Frontend.CodeRowTermStep
open private Least.liveNum from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastGuardDrop
open Row.Rejection.Term (LookupRules readLookup writeLookup withLookup)
variable {Q : HF.Formula n}

theorem liveTriple (B : Tag.Supplied Γ G s Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (nc : Pf Γ (number c) 0)
    (v : Pf Γ (tripleF (s 4) c τ y) 0) :
    Pf Γ (.mem y (s 2)) (2^230) := by
  have r : LookupRules := ⟨fun g a h => readLookup g a h,
    fun g a b u v h => writeLookup g a b u v h⟩
  refine pad (withLookup (d:=2^229+49) (p:=.mem y (s 2)) r B.ground
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f e L tl
  let C := B.map e
  let u : Row.Rejection.Term.Context Δ (f (s 2)) (f (s 4)) L (f τ) :=
    Row.Rejection.Term.Context.mk C.basis C.ground tl (pad C.terms (by decide)) (pad (carry e live) (by decide))
  have a := carry e v
  rw [tripleMap] at a
  exact (Row.Rejection.Term.Context.fromTriple u (pad (Row.MP.numMap e nc) (by decide)) a).1

theorem withVariable (B : Tag.Supplied Γ G s Λ)
    (paid : Row.Rejection.Term.law ∈ Λ) (live : Pf Γ (.mem τ (s 2)) 0)
    (nz : Pf Γ (number z) 0) (sz : depth Q ≤ 2000)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y, Pf Δ (.mem y (f (s 2))) 0 →
        Pf Δ (variableValue (f (s 2)) (f (s 4)) (f τ) (f z) y) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (max d (2^232)+2^230+20000) := by
  refine pad (Row.Unary.Alignment.withTagZero (d:=max d (2^232)+2^230+4000)
    B.basis (pad nz (by decide)) sz ?_) (by omega)
  intro m Δ f e c nc tag
  let C := B.map e
  have tot := Row.Rejection.Term.totality C.basis C.ground (C.laws _ paid)
    (pad C.terms (by decide)) (pad (carry e live) (by decide)) (pad nc (by decide))
  let P := tripleF (f (s 4)).succ c.succ (f τ).succ 0
  let Ω := P :: Δ.map (rename Fin.succ)
  let h := Strong.bind Δ P
  let v : Pf Ω P 0 := get List.mem_cons_self
  have nx := Row.MP.numMap h nc
  have ly := liveTriple (y:=0) (C.map h) (carry h (carry e live)) nx v
  have a := valueIntro (pad (Least.liveNum (C.map h).ground nx) (by decide)) (pad nx (by decide))
    (pad (mapTag h tag) (by decide)) (pad v (by decide))
  let L := HF.Formula.mem 0 (f (s 2)).succ
  let A := variableValue (f (s 2)).succ (f (s 4)).succ (f τ).succ (f z).succ 0
  let b := Force.comp (Force.addContext Ω L) (Force.addContext (L::Ω) A)
  have u := body (Force.comp (Force.comp e h) b) 0 (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have p := (u.inlineProof (extra L a)).inlineProof ly
  refine pad (tot.exE (p:=P) (q:=rename f Q) (e:=2^230+(3200+d)) ?_
    (room (by rw [depth_ex,GuardRewrite.Lookup.tripleDepth];decide))
    (room (by rw [depth_rename];omega))) (by omega)
  rw [Line.rename_comp]
  exact p

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
