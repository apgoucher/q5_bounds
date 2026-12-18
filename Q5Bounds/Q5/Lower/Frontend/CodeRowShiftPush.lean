import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftMatch
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPushed
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignPushBound

/-! # Extending both stacks by the same bound value -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get)
open DecoderLookup (orderedDepth entryDepth iffF)
open Source.Forcing.Arithmetic.Test (tagged)
open Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_and Line.rename_comp Line.rename_ex Line.rename_or
  Line.rename_pair Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {i T N a z x U D b s t : Fin n}
    {head formula : Bool}

open Strong (extra carry)
open Rejection.Trail (Fits done)
variable {w h s' t' : Fin n}

private theorem Push.shiftHead (C : Push Γ U T h s t s' t')
    (u : Pf Γ (headSlot head T s t z) 96) (nz : Pf Γ (number z) 512)
    (step : Pf Γ (successor z w) 0) :
    Pf Γ (headSlot head T s' t' w) (96 + 2^236) := by
  cases head
  · change Pf Γ (.imp .bot .bot) _
    change Pf Γ (.imp .bot .bot) _ at u
    exact pad u (by decide)
  let H := oldHead T s t z
  let i := Force.addContext Γ H
  have r := (C.map i).headPort (z:=z) (w:=w) (get List.mem_cons_self)
    (extra H nz) (extra H step)
  change Pf Γ (oldHead T s t z) _ at u
  change Pf Γ (oldHead T s' t' w) _
  exact r.inlineProof u

theorem Push.matching (C : Push Γ U T h s t s' t')
    (u : Pf Γ (matchingAt head U T N z s t) 0) (nz : Pf Γ (number z) 512)
    (step : Pf Γ (successor z w) 0) :
    Pf Γ (matchingAt head U T N w s' t') (2^236 + 192) := by
  obtain ⟨_,_,fr,bd,hd⟩ := matchingParts u
  let F := oldFree T s t N
  let B := oldBound T s t z
  have free := (C.map (Force.addContext Γ F)).free (N:=N) (get List.mem_cons_self)
  have bound := (C.map (Force.addContext Γ B)).transfer (z:=z) (w:=w)
    (get List.mem_cons_self) (extra B nz) (extra B step)
  have x : Pf Γ (oldFree T s' t' N) (72+2^236) := free.inlineProof fr
  have y : Pf Γ (oldBound T s' t' w) (96+2^236) := bound.inlineProof bd
  have r := C.shiftHead hd nz step
  have l := (done C.us').and ((done C.ut').and ((done x).and ((done y).and (done r))))
  unfold matchingAt
  exact pad (l ((matchingSize head U T N w s' t').trans (by decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
