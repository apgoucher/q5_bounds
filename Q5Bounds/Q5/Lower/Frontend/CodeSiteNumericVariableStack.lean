import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagStackLookup
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagUnwrap
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedOne

/-! # Shifting a lookup past one newly bound head

The old position can be any internal number. Its successor is decoded
from the arithmetic sum appearing in the emission rule.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open Source.Forcing.Arithmetic.Test (tagged)
open Source.Forcing.Decoder (four)
open SetArithmetic (rename two three)
open GraphKit (depth depth_ex depth_and depth_rename)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term (tripleMap)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Strong (Pf K carry pad get ap extra room fit)
open Least (someIn)
open private Line.rename_number Line.rename_comp Line.rename_num Line.rename_pair Line.rename_plus
  Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Row.MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U T D H σ τ x y i j k z a N h p b w r u v : Fin n}
  {good : HF.Formula 1} {Q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (numeralF)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Unary.Alignment (readAgree equalUse)
open private Least.tagNum from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastGuardDrop
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)}
  {s : Fin 6 → Fin n} {c : Fin n}

theorem newestValue (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (_live : Pf Γ (.mem τ (s 2)) 0) (arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a τ σ) 0) (live' : Pf Γ (.mem σ (s 2)) 0)
    (zero : Pf Γ (numeralF z 0) 0) (tag : Pf Γ (tagged 0 x z) 0) :
    Pf Γ (tripleF (s 4) x σ a) (2^234) := by
  rw [numeralF] at zero
  let P := number x
  let C := B.map (Force.addContext Γ P)
  have h := Row.Unary.Lookup.top C.basis C.ground (C.laws _ add)
    (pad C.terms (by decide)) (extra P (pad live' (by decide))) (extra P arg)
    (extra P ord) (get List.mem_cons_self) (extra P tag) (extra P zero)
  exact pad (h.inlineProof (Least.tagNum tag)) (by decide)

theorem olderValue (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (ord : Pf Γ (ordered a τ σ) 0)
    (live' : Pf Γ (.mem σ (s 2)) 0) (nz : Pf Γ (number z) 0)
    (step : Pf Γ (successor z c) 0) (tag : Pf Γ (tagged 0 x c) 0)
    (v : Pf Γ (variableValue (s 2) (s 4) τ z u) 0) :
    Pf Γ (tripleF (s 4) x σ u) (2^232+806) := by
  refine withValue (d:=2^232+6) v (by rw [GuardRewrite.Lookup.tripleDepth (s 4) x σ u];decide) ?_
  intro o Θ g e y _ ty t
  let C := B.map e
  have q := carry e ord
  rw [Order.renameOrdered] at q
  have current := Row.MP.Tag.mapTag e tag
  have paths : Row.Rejection.Term.SameLookup Θ (g σ) (g τ) (g x) y :=
    Row.Unary.Lookup.boundTail C.basis C.ground (pad q (by decide))
    (C.laws _ add) (Row.MP.numMap e nz) (j:=g c) (carry e step) current ty
  have eq := readAgree C.basis C.ground (pad C.terms (by decide))
    (pad (carry e live) (by decide)) (pad (carry e live') (by decide)) (by decide)
    ty current (fun i b => (paths i b).symm)
  rw [tripleMap]
  exact equalUse eq t

theorem shiftedValue (B : Tag.Supplied Γ G s Λ) (add : adjoinF ∈ Λ)
    (live : Pf Γ (.mem τ (s 2)) 0) (_arg : Pf Γ (.mem a (s 2)) 0)
    (ord : Pf Γ (ordered a τ σ) 0) (live' : Pf Γ (.mem σ (s 2)) 0)
    (nz : Pf Γ (number z) 0) (one : Pf Γ (numeralF b 1) 0)
    (sum : Pf Γ (plus z b c) 0) (tag : Pf Γ (tagged 0 x c) 0)
    (v : Pf Γ (variableValue (s 2) (s 4) τ z u) 0) :
    Pf Γ (tripleF (s 4) x σ u) (2^234) := by
  have step := Row.Rejection.Probe.Calc.readSucc B.basis sum (pad one (by decide))
  let P := successor z c
  let C := B.map (Force.addContext Γ P)
  have h := olderValue C add (extra P live) (extra P ord) (extra P live') (extra P nz)
    (get List.mem_cons_self) (extra P tag) (extra P v)
  exact pad (h.inlineProof step) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
