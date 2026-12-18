import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignNext
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryWeaken
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflBase

/-! # Building the free assignment at a strengthening row

Slot zero can hold any live object. Use the current stack itself so
that no new object must be found. The marked graph on N+1 slots then
identifies the old positive slots with the new free variables.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and)
open Strong (Pf pad get carry extra fit)
open HistoryAgreement.Graph (Ground)
open MP.Witness.Reach (Base)
open MP.Witness (into fork parts)
open Recognize (site)
open Alignment (oldFree freeMap assignTest withNextShift)
open Row.Rejection (registered tableOf funding additional decoderGround lookupBase liveAssignment)
open Rejection.Trail (Fits done)
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

variable {n m : Nat} {Γ : List (HF.Formula n)} {U T N x : Fin n}

theorem shiftedFreeMap (f : Fin n → Fin m) :
    rename f (shiftedFree U T N x) = shiftedFree (f U) (f T) (f N) (f x) := by
  rw [shiftedFree,Line.rename_ex,Line.rename_and,rename,freeMap]
  rfl

private theorem generate (A : Base Γ) (G : Ground Γ U)
    (fees : Rejection.Probe.Logic.Paid Γ additional)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem x U) 0) (ni : Pf Γ (number N) 512) :
    Pf Γ (shiftedFree U T N x) (2^240) := by
  have paid := fees.tests Rejection.Term.test List.mem_cons_self
  have sep := fees.tests assignTest (.tail _ List.mem_cons_self)
  refine pad (withNextShift (d:=2^237+600068) A G paid sep fees.adjoin terms
    (pad live (by decide)) live ni ((shiftedFreeSize ..).trans (by decide)) ?_) (by decide)
  intro m Δ f e s i p F
  have g := F.free (DecoderArithmetic.Values.closedMap e paid) (carry e live) p
  rw [shiftedFreeMap]
  apply Fits.some s _ ((shiftedFreeSize ..).trans (by decide))
  rw [Line.rename_and,rename,freeMap]
  exact (done F.assigned).and (done g)

theorem make (A : Base Γ) (G : Ground Γ U)
    (fees : Rejection.Probe.Logic.Paid Γ additional)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem x U) 8192) (ni : Pf Γ (number N) 512) :
    Pf Γ (shiftedFree U T N x) (2^241) := by
  let H := HF.Formula.mem x U
  have i := Force.addContext Γ H
  have r := generate (A.map i) (G.map i) (fees.map i)
    (extra H terms) (x:=x) (get List.mem_cons_self) (extra H ni)
  exact pad (r.inlineProof live) (by decide)

theorem fees : Rejection.Probe.Logic.Paid hypotheses additional := by
  have j : Force.extend id (tableOf registered) (initial 1) := by
    intro p hp
    rw [renameId]
    exact .tail _ (.tail _ hp)
  have e := Force.comp (Force.comp j (into (initial 1) 4))
    (into (fork (initial 1) 4) 1)
  exact funding.map (Force.comp e (Force.addContext (opened (initial 1) 4) (atAll loc 0)))

theorem assignment : Pf hypotheses (shiftedFree (loc (site 2)) (loc (site 4)) 1 (loc 9))
    (2^241) := by
  have z := (parts (fork (initial 1) 4) 1).1
  exact make (lookupBase.map toRow) (decoderGround.map toRow) fees
    (Rejection.Probe.Logic.Refl.terms toRow) (carry toRow liveAssignment)
    (pad (extra (atAll loc 0) z) (by decide))

end Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
end
