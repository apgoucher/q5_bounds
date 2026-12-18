import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableSample
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableUnique

/-! # The value of the source lookup works for all coded assignments

At a new numerical assignment, sample its witness at the original
index and compare with the retained lookup at that index. The arbitrary
assignment need not be the one used to choose the output.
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

theorem hitVariable (C : Env Γ U T σ) (sg : depth good ≤ 1000)
    (m : Pf Γ (.mem i N) 0) (v₀ : Pf Γ (variableValue U T σ i u) 3200)
    (t : Pf Γ (tagged 0 x j) 0) (sum : Pf Γ (plus i w j) 24)
    (a₀ : Pf Γ (Assigned good T σ N w a) 0) :
    Pf Γ (CanHit good 0 x a u) (2^231+600400) := by
  refine sample (d:=2^231+600000) sg a₀ m
    ((canHitSize sg (k:=0) (by decide) ..).trans (by decide)) ?_
  intro o Θ g e b y z k row
  obtain ⟨_,_,hb,hs,ht,hh⟩ := sampleValue (C.ground.map e) sg row
  have l := carry e v₀
  rw [valueMap] at l
  have eq := uniqueValue (C.map e) hb l
  have q := carry e sum
  rw [Line.rename_plus] at q
  have src := sameSource (C.base.map e) (Row.MP.Tag.mapTag e t) q ht hs
  rw [canHitMap]
  exact preserveHit (C.base.map e) sg src eq hh

theorem totalVariable (C : Env Γ U T σ) (sg : depth good ≤ 1000)
    (m : Pf Γ (.mem i N) 0) (v₀ : Pf Γ (variableValue U T σ i u) 3200)
    (t : Pf Γ (tagged 0 x j) 0) (sum : Pf Γ (plus i w j) 24) :
    Pf Γ (total good U T σ N w x u) (2^231+601000) := by
  let L := HF.Formula.mem 0 U.succ
  let Z := number (0 : Fin (n+1))
  let A := Assigned good T.succ σ.succ N.succ w.succ 0
  let Δ := L :: Γ.map (rename Fin.succ)
  have e := Force.comp (Strong.bind Γ L)
    (Force.comp (Force.addContext Δ Z) (Force.addContext (Z::Δ) A))
  have l := carry e v₀
  rw [valueMap] at l
  have q := carry e sum
  rw [Line.rename_plus] at q
  have h := hitVariable (a:=0) (C.map e) sg (carry e m) l (Row.MP.Tag.mapTag e t) q
    (get List.mem_cons_self)
  exact pad ((done h).imp.imp.imp.all ((totalSize sg U T σ N w x u).trans (by decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
