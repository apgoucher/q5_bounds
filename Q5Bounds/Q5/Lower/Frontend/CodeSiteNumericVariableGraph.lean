import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableTracked
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackVariable
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackIssue
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitVariables

/-! # Every actual variable emission tests exactly the tracked result -/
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

open Source.Forcing.Arithmetic.Test (numeralF pairF)
open Index.Emit (operator)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)}
  {s : Fin 6 → Fin n} {R c t b' : Fin n}

theorem context (B : Tag.Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0) :
    Env Γ (s 2) (s 4) σ :=
  ⟨B.basis,B.ground,pad B.terms (by decide),pad live (by decide)⟩

private theorem atComparison (B : Tag.Supplied Γ G s Λ)
    (live : Pf Γ (.mem τ (s 2)) 0)
    (np : Pf Γ (number p) 0)
    (tb : Pf Γ (tagged 0 b z) 0) (tc : Pf Γ (tagged 0 c k) 0)
    (t3 : Pf Γ (numeralF t 3) 0) (outer : Pf Γ (pairF t b' p) 0)
    (inner : Pf Γ (pairF b c b') 0)
    (val : Pf Γ (variableValue (s 2) (s 4) τ k u) (2^231+549000)) :
    Pf Γ (agreement (s 2) (s 4) (s 3) p τ z u) (2^235+2^232) := by
  let P := variableValue (s 2) (s 4) τ k u
  have e := Force.addContext Γ P
  have h := variableEq (u:=u) (B.map e) (extra P live) (extra P np) (extra P tb)
    (extra P tc) (extra P t3) (extra P outer) (extra P inner) (get List.mem_cons_self)
  exact pad (h.inlineProof val) (by decide)

theorem variableAgreement (B : Tag.Supplied Γ G s Λ)
    (fixed : Least.Fixed Γ operator R (s 2) (s 2) (s 2) H)
    (live : Pf Γ (.mem σ (s 2)) 0)
    (li : Pf Γ (.mem i (s 2)) 8192) (m : Pf Γ (.mem i N) 0)
    (sum : Pf Γ (plus i w j) 0) (tx : Pf Γ (tagged 0 x j) 0)
    (v : Pf Γ (variableValue (s 2) (s 4) σ i u) 3200)
    (lt : Pf Γ (.mem τ (s 2)) 0) (np : Pf Γ (number p) 0)
    (rz : Pf Γ (pairF r z h) 0) (row : Pf Γ (entryF 0 H h x p) 0)
    (tr : Pf Γ (Tracks (s 2) (s 4) σ τ N w r) 0) :
    Pf Γ (agreement (s 2) (s 4) (s 3) p τ z u) (2^236) := by
  let L := agreement (s 2) (s 4) (s 3) p τ z u
  let P := L.imp .bot
  have l : depth L ≤ 500 := by
    simp only [L,agreement,depth_and,Row.MP.satDepth,valueSize,depth]
    decide
  have e := Force.addContext Γ P
  have bad : Pf (P::Γ) .bot (2^235+2^233) := by
    refine pad (Index.Emit.variableRow (d:=2^235+2^232+1) (B.basis.map e) (fixed.map e)
      (extra P tx) (extra P rz) (extra P row) ?_) (by decide)
    intro o Θ g ext k b c t q _ second tb tc t3 outer inner
    have f := Force.comp e ext
    have a := carry f sum
    have b' := carry f v
    have c' := carry f tr
    rw [Line.rename_plus] at a
    rw [valueMap] at b'
    rw [tracksMap] at c'
    have vv := trackedValue ((context B live).map f) c' (carry f m) (carry f li)
      (pad a (by decide)) (pad second (by decide)) b'
    have eq := atComparison (B.map f) (carry f lt) (Row.MP.numMap f np) tb tc t3 outer inner vv
    have no := carry ext (get (Γ:=P::Γ) (p:=P) (d:=0) List.mem_cons_self)
    unfold P L at no
    rw [rename,agreementMap] at no
    exact ap no eq
  exact bad.impI.classical.enlarge (by simp only [P,K,price,depth];omega) (by decide)

theorem variableEmission (B : Tag.Supplied Γ G s Λ)
    (fixed : Least.Fixed Γ operator R (s 2) (s 2) (s 2) H)
    (live : Pf Γ (.mem σ (s 2)) 0)
    (ni : Pf Γ (number i) 0) (m : Pf Γ (.mem i N) 0)
    (sum : Pf Γ (plus i w j) 0) (tx : Pf Γ (tagged 0 x j) 0)
    (v : Pf Γ (variableValue (s 2) (s 4) σ i u) 3200) :
    Pf Γ (emission H (s 2) (s 4) (s 3) σ N w x u) (2^236+256) := by
  have li := Row.Rejection.Term.inRegion B.ground (pad ni (by decide))
  apply makeEmission
  intro o Θ g e τ r z p h lt _ _ np _ rz row tr
  have a := carry e sum
  have b := carry e v
  rw [Line.rename_plus] at a
  rw [valueMap] at b
  exact variableAgreement (B.map e) (fixed.map e) (carry e live)
    (pad (carry e li) (by decide)) (carry e m) a (Row.MP.Tag.mapTag e tx)
    b lt np rz row tr

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
