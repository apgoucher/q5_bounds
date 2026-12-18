import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMarkName
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecision
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryLifts
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryOld

/-! # Refining a decision into an earlier active mark

The tag which activates a later member of the old image names an earlier
condition. Projecting a common refinement to both earlier conditions
makes the old child active while preserving the later decision. -/
set_option pp.maxSteps 1800
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Readback
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf K Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open HeadForcing
open HeadForcing.Dependent (History Link)
open HeadForcing.Dependent.Transition
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Atoms.EqLogic (active memAt eqAt)
open GroundRules (Ready Rule)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w V : Site n} {X T Z : Fin n} {f : Fin n → Fin m}
  {S Y F E σ p q r z c a i b u x y j H t v : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open GraphKit.Orders (cutF)
open Atoms.EqLogic (carryActive)
open Hierarchy.FirstHead (renameAtomic)
variable {κ h h₀ o k : Fin n}

def Projects (Γ : List (HF.Formula n)) (w V : Site n) (κ : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ r p h, Pf Δ (Force.valid (V.map f) r) 512 → Pf Δ (Force.valid (w.map f) p) 512 →
      Pf Δ (Force.valid (w.map f) h) 512 → Pf Δ (cutF r (f κ) h) 512 →
      Pf Δ (edge (V.map f) r p) (2^245) → Pf Δ (edge (w.map f) h p) (2^246)

theorem Projects.map (a : Projects Γ w V κ) (k : Force.extend f Γ Δ) :
    Projects Δ (w.map f) (V.map f) (f κ) := fun j => a (comp k j)

theorem shiftCut (j : Force.extend f Γ Δ) (a : Pf Γ (cutF Z κ h₀) d) :
    Pf Δ (cutF (f Z) (f κ) (f h₀)) d := by
  have r := carry j a
  rw [Order.Compose.renCut] at r
  exact r

structure Base (Γ : List (HF.Formula n)) (w V : Site n) (κ Z h₀ : Fin n) : Prop where
  early : Short.Rules Γ w
  later : Short.Rules Γ V
  ramps : Ramps Γ w V κ
  projects : Projects Γ w V κ
  live : Pf Γ (Force.valid V Z) 512
  low : Pf Γ (Force.valid w h₀) 512
  cut : Pf Γ (cutF Z κ h₀) 512

theorem Base.map (u : Base Γ w V κ Z h₀) (j : Force.extend f Γ Δ) :
    Base Δ (w.map f) (V.map f) (f κ) (f Z) (f h₀) :=
  ⟨u.early.map j,u.later.map j,u.ramps.map j,Projects.map u.projects j,carryValid j u.live,
    carryValid j u.low,shiftCut j u.cut⟩

theorem promisedSize (V : Site n) (Z T p i u : Fin n) :
    depth (promised V Z T p i u) ≤ 240 := by
  have sm := Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2)
    (0:Fin (n+1)) V.carrier.succ V.order.succ (three T.succ i.succ u.succ)
  rw [show depth (entry (0:Fin 3) 1 2) = 24 by decide +kernel] at sm
  change depth (Link (V.map Fin.succ) 0 T.succ i.succ u.succ) ≤ 86+4*24 at sm
  simp only [promised,depth,Force.valid,Atoms.EqLogic.edgeDepth]
  omega

theorem usePromise (o : Pf Γ (promised V Z T p i u) 512)
    (vr : Pf Γ (Force.valid V r) 512) (rz : Pf Γ (edge V r Z) d) (rp : Pf Γ (edge V r p) e) :
    Pf Γ (Link V r T i u) (max 1024 (max d e)+3) := by
  have hit := Hit.mk o ((promisedSize ..).trans (by decide))
  unfold promised at hit
  have f := (hit.atSlot r).pf
  simp only [rename,Link,tr,renameAtomic,SetArithmetic.three_map] at f
  have a : Pf Γ ((Force.valid V r).imp ((edge V r Z).imp
      ((edge V r p).imp (Link V r T i u)))) 514 := f
  exact pad (ap (ap (ap a vr) rz) rp) (by omega)

theorem Covers' (cov : Covers Γ V Z k o) (vr : Pf Γ (Force.valid V r) 512)
    (rz : Pf Γ (edge V r Z) d) (rk : Pf Γ (edge V r k) e) :
    Pf Γ (edge V r o) (d+e+2^245) := by
  let A := edge V r Z
  let B := edge V r k
  have j : Force.extend id Γ (B::A::Γ) := Atoms.EqLogic.keep fun _ t => .tail _ (.tail _ t)
  have a := cov j r (carryValid j vr) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad ((a.inlineProof (Order.extra A rk)).inlineProof rz) (by omega)

theorem Base.promise (s : Base Γ w V κ Z h₀) (cov : Covers Γ V Z k o)
    (vo : Pf Γ (Force.valid V o) 512) (vk : Pf Γ (Force.valid w k) 512)
    (vp : Pf Γ (Force.valid w p) 512) (pk : Pf Γ (edge w p k) (2^245))
    (held : Pf Γ (Link V o T i u) 512) : Pf Γ (promised V Z T p i u) (2^247) := by
  let W := V.map Fin.succ
  let Δ := edge W 0 p.succ :: edge W 0 Z.succ :: Force.valid W 0 :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Δ := fun _ a =>
    .tail _ (.tail _ (.tail _ (List.mem_map_of_mem a)))
  have vr : Pf Δ (Force.valid W 0) 512 := get (.tail _ (.tail _ List.mem_cons_self))
  have rz : Pf Δ (edge W 0 Z.succ) 512 := get (.tail _ List.mem_cons_self)
  have rp : Pf Δ (edge W 0 p.succ) 512 := get List.mem_cons_self
  have O := s.later.O.map j
  have rk := ap (ap (ap (ap (ap (O.trans k.succ p.succ 0) (carryValid j (s.ramps.up vk)))
    (carryValid j (s.ramps.up vp))) vr) rp) (carryEdge j (s.ramps.edgeUp vp vk pk))
  have ro := Covers' (cov.map j) vr rz rk
  let A := edge W 0 o.succ
  have vo₂ := carryValid j vo
  have held₂ := Short.carryLink j held
  have trf : Pf (A::Δ) (Link W 0 T.succ i.succ u.succ) (max 512 (2^239) + 1500) := Short.belowLink (O.map (Force.addContext Δ A))
    (Order.extra A vo₂) (Order.extra A vr) (get List.mem_cons_self)
    (Order.extra A held₂)
  exact pad ((done (trf.inlineProof ro)).imp.imp.imp.all ((promisedSize ..).trans (by decide)))
    (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Readback
end
