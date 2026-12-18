import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonDense

/-! # A simultaneous hit supplies the positive test of the second filter -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

/-- Every common extension of q and the low condition a extends s. -/
def covers (w : Site n) (q a s : Fin n) : HF.Formula n :=
  let W := w.map Fin.succ
  .all ((Force.valid W 0).imp ((edge W 0 q.succ).imp
    ((edge W 0 a.succ).imp (edge W 0 s.succ))))

theorem coversMap (f : Fin n → Fin m) :
    rename f (covers w q a s) = covers (w.map f) (f q) (f a) (f s) := rfl

theorem coversSize (w : Site n) (q a s : Fin n) : depth (covers w q a s) ≤ 90 := by
  simp only [covers,depth,Force.valid,Atoms.EqLogic.edgeDepth]
  decide

theorem useCover (h : Pf Γ (covers w q a s) 512) (vv : Pf Γ (Force.valid w v) 512)
    (vq : Pf Γ (edge w v q) d) (va : Pf Γ (edge w v a) e) :
    Pf Γ (edge w v s) (max 1024 (max d e)+3) := by
  have hit := Hit.mk h ((coversSize ..).trans (by decide))
  unfold covers at hit
  have f : Pf Γ ((Force.valid w v).imp ((edge w v q).imp
      ((edge w v a).imp (edge w v s)))) 514 := (hit.atSlot v).pf
  exact pad (ap (ap (ap f vv) vq) va) (by omega)

theorem positiveOf (D : Foundation.Data Γ w)
    (vs : Pf Γ (Force.valid w s) 512) (h : Pf Γ (covers w q a s) 512)
    (m : Pf Γ (memAt w s x y) d) :
    Pf Γ (positive w q a x y) (max (2^244) d+14) := by
  let W := w.map Fin.succ
  let Δ := edge W 0 a.succ :: edge W 0 q.succ :: Force.valid W 0 :: Γ.map (rename Fin.succ)
  have k : Force.extend Fin.succ Γ Δ := fun _ u =>
    .tail _ (.tail _ (.tail _ (List.mem_map_of_mem u)))
  have vt : Pf Δ (Force.valid W 0) 512 := get (.tail _ (.tail _ List.mem_cons_self))
  have hs : Pf Δ (covers W q.succ a.succ s.succ) 512 := carry k h
  have ts := useCover (d:=0) (e:=0) hs vt (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have xy := lower (D.map k) (carryValid k vs) vt ts (carryMem k m)
  exact pad ((done xy).imp.imp.imp.all ((positiveSize ..).trans (by decide)))
    (by unfold Force.T; omega)

theorem hit (D : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vq : Pf Γ (Force.valid w q) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rq : Pf Γ (edge w r q) (2^245)) (ord : Pf Γ (op x c j) 24)
    (m : Pf Γ (memAt w r x y) (2^246+1024))
    (vv : Pf Γ (Force.valid w v) 512) (vr' : Pf Γ (edge w v r) (2^245))
    (va : Pf Γ (edge w v a) 512) (vs : Pf Γ (Force.valid w s) 512)
    (meet : Pf Γ (settled w j y s) 512) (all : Pf Γ (covers w q a s) 512) :
    Pf Γ (positive w q a x y) (2^246+1046) := by
  have vq' := ap (ap (ap (ap (ap (O.trans q r v) vq) vr) vv) vr') rq
  have v' := useCover all vv vq' va
  have xy := lower D vr vv vr' m
  exact pad (positiveOf D vs all (read meet ord vv v' xy)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
