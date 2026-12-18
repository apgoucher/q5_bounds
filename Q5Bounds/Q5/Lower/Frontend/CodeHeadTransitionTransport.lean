import Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionGround
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstRename

/-! # Returning a transition on the history supplied by the DC caller -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (three)
open GraphKit (depth)
open Force (Pf Site get pad ap carryValid)
open Atoms.EqLogic (memAt eqAt)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
namespace Dependent.Transition
variable {n d e h k : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {κ X U B T t R H p b a y s I i : Fin n}

/-- The normalized history is used only to write the row of the bounded
relation. The returned edge has the caller's original argument. -/
theorem Ground.transport (u : Ground Γ w I X H)
    (table : Table Γ test (params w κ X U B T t) H R)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (vp : Pf Γ (Force.valid w p) 512)
    (aI : Pf Γ (.mem a I) 513)
    (act : Pf Γ (Atoms.EqLogic.active w p y X) h)
    (idx : Pf Γ (memAt w p i κ) d) (law : Pf Γ (moveAt w p i s y b κ X U B T t) e)
    (eq : Pf Γ (eqAt w p s a) k) :
    Pf Γ (Link w p R s y) (max (max d e) (max h (max (k+Force.T+1) (2^248)))+20000) := by
  let l := k+Force.T+1
  have big : Force.T+1 ≤ l := by unfold l; omega
  have sa : Pf Γ (eqAt w p s a) l := pad eq (by unfold l; omega)
  have as' : Pf Γ (eqAt w p a s) l := by
    have j := Force.addContext Γ (eqAt w p s a)
    have r : Pf (eqAt w p s a :: Γ) (eqAt w p a s) Force.T :=
      (A.map j).symmetry (carryValid j vp) (get List.mem_cons_self)
    exact pad (r.inlineProof eq) (by unfold l; omega)
  have refl (x : Fin n) : Pf Γ (eqAt w p x x) l :=
    pad (ap (A.here.refl p x) vp) (by unfold Force.T at *; omega)
  have arg : EqualAt Γ w p (arguments s y b κ X U B T t) (arguments a y b κ X U B T t) l :=
    ⟨Fin.cases sa (fun j => refl (arguments s y b κ X U B T t j.succ)),
      Fin.cases as' (fun j => refl (arguments s y b κ X U B T t j.succ))⟩
  have sz : depth allowed ≤ 140 := by decide +kernel
  let D := max (max d e) (max h (max l (2^248)))
  have hl : l ≤ D := le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_max_right ..))
  have hd : d ≤ D := le_trans (le_max_left ..) (le_max_left ..)
  have he : e ≤ D := le_trans (le_max_right ..) (le_max_left ..)
  have hh : h ≤ D := le_trans (le_max_left ..) (le_max_right ..)
  have hm : 2^248 ≤ D := le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_max_right ..))
  have move : Pf Γ (moveAt w p i a y b κ X U B T t) (D+5181) :=
    pad (ap ((arg.fresh A vp i big).transfer A vp big sz) law) (by omega)
  have found := u.produce table A O E pair vp aI act idx move
  have back : EqualAt Γ w p (three R a y) (three R s y) l :=
    ⟨Fin.cases (refl R) (Fin.cases as' (Fin.cases (refl y) (fun j => j.elim0))),
      Fin.cases (refl R) (Fin.cases sa (Fin.cases (refl y) (fun j => j.elim0)))⟩
  have sl : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  change Pf Γ (Link w p R s y) (D+20000)
  exact pad (ap (back.transfer A vp big sl) found) (by omega)

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
