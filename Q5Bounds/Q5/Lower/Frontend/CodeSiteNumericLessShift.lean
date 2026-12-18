import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitInitial

/-! # Transferring one successor between the two addends of a displaced lookup -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open AddSeed (Pf get pad ap extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open private Line.rename_plus Line.rename_number Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W N H D A R U T p b c σ τ τ' h j' r' z' u' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Row.MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Least.liveNum from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastGuardDrop
open private withTrackAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableTracked
variable {w' N' σ' i' : Fin n}

open DecoderArithmetic
open private Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
namespace Rebase

theorem shift (A : Base Γ) (ni : Pf Γ (number i) 512)
    (si : Pf Γ (successor i i') 24) (sw : Pf Γ (successor w w') 24)
    (h : Pf Γ (plus i' w j) 48) : Pf Γ (plus i w' j) 68000 := by
  have pick := A.facts.data.sum ni (Difference.guards h).2
  refine pad (Values.pick (p:=plus i w' j) (e:=67000) Values.addSize pick
    (by rw [Unpair.plusDepth];decide) ?_) (by decide)
  intro m Δ f e z nz sum
  have s : Pf Δ (plus (f i) (f w) z) 24 := sum
  rw [Line.rename_plus]
  refine pad (Values.pickSucc (p:=plus (f i) (f w') (f j)) (e:=66000) (A.map e).facts.data
    (pad nz (by decide)) (by rw [Unpair.plusDepth];decide) ?_) (by decide)
  intro l Θ g a t _ step
  rw [Line.rename_plus]
  let u := Force.comp e a
  have F := (A.map u).facts
  have sr := Unpair.plusMap a s
  have b := Unpair.advanceSum F.data (pad sr (by decide)) (Values.succMap a (Values.succMap e sw)) step
  have c := Unpair.LeftProof.leftAddSmall F.data F.compare F.addInd
    (Values.succMap a (Values.succMap e si)) step (pad sr (by decide))
  let P := plus (g (f i')) (g (f w)) t
  let Q := plus (g (f i)) (g (f w')) t
  have G := F.map (Force.addContext Θ P)
  have eq := Unpair.LeftProof.sameAdd (x:=g (f i')) (y:=g (f w)) (u:=t) G.data G.compare
    (get List.mem_cons_self) (extra P (Unpair.plusMap a (Unpair.plusMap e h)))
  have H := G.map (Force.addContext (P::Θ) Q)
  have j' := Unpair.LeftProof.moveOutput (x:=t) (i:=g (f i)) (j:=g (f w'))
    H.data.basis.env (extra Q (pad eq (by decide))) (get List.mem_cons_self)
  exact pad ((j'.inlineProof (extra P b)).inlineProof c) (by decide)

theorem below (A : Base Γ) (nN : Pf Γ (number N) 512)
    (step : Pf Γ (successor N N') 24) (si : Pf Γ (successor i i') 24)
    (lt : Pf Γ (.mem i N) 24) : Pf Γ (.mem i' N') 2800 := by
  have r := Unpair.successorBelow A.facts.data (Row.MP.Witness.Reach.Grow.comparisons A) si nN lt
  exact pad (ap (AddAdvance.successorTest (pad step (by decide)) i').2 r) (by decide)

end Rebase

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
