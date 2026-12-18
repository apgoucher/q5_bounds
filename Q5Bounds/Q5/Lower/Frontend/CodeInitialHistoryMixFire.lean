import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMixFire
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixRegion

/-! # Projected history rows before the full verifier is installed

The upper site's ground laws already supply composition of steps.
Combine them with its carrier and edge descriptions to run the same
trigger as at the final site. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded small level ordOfReg)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Prepared.Bearing.HeadSite.Five.Mixing (TriggerBasis spec specMap)
open Prepared.Bearing.HeadSite.Five.HistoryTable (atOrdinal)
open GraphKit.Orders (carrierF edgeF cutF relationF stepF regularF)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
open private Order.recordFits from Q5Bounds.Q5.Lower.Frontend.CodeOrderCompose
open Greatest.Permutation.Mixed (carryLaw)
open HeadForcing.Dependent.Transition.Short (Admits)
namespace GeneralMix
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
  {b g z h i σ C R κ N X D B T Y G E L K₀ F o : Fin n}

open GraphCollect.Assemble.Gap.Early.Index
open private DC.First.steps from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstPreorder
open MixedHistory.Projected (FireData fireAtRecord)

theorem Region.basis (Z : Region Γ w θ H h M) :
    TriggerBasis DC.First.ordLaws Γ h := by
  obtain ⟨j,i⟩ := Z.table.ground
  refine ⟨?_, DC.First.steps, Z.pair, Z.un⟩
  intro p hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
  have t := i _ (List.mem_map_of_mem (f:=Order.closed 7) hz)
  rw [Order.closed,Line.rename_comp] at t
  rw [closedAtInput,Line.rename_comp]
  rwa [show (fun _ : Fin 1 => h) ∘ (Fin.elim0 : Fin 0 → Fin 1) =
    j ∘ (Fin.elim0 : Fin 0 → Fin 7) from funext fun k => k.elim0]

theorem Region.fireData (Z : Region Γ w θ H h M) :
    FireData Γ w θ H h M :=
  ⟨Z.lo,Z.hi,Z.env,Z.lt,Z.upper.carrier,
    fun i => (Z.map i).upper.readEdge,fun i => (Z.map i).upper.write⟩

attribute [local irreducible] stepF regularF cutF Order.history

theorem generalFire (Z : Region Γ w θ H h M) (law : Order.closed n Order.Change.law ∈ Γ)
    (label : Pf Γ (Order.describes carrierF C θ) 24)
    (lim : Pf Γ (Head.limitAt θ) 0)
    (desc : Pf Γ (spec z M v C w.carrier θ E) 0)
    (vq : Pf Γ (.mem q C) 0) (vx : Pf Γ (Force.valid w x) 0)
    (hit : Pf Γ (entry E q x) 0) (cut : Pf Γ (cutF x θ b) 0)
    (vr : Pf Γ (Force.valid w r) 0)
    (rz : Pf Γ (edge w r z) 0) (rq : Pf Γ (edge w r q) 0)
    (qb : Pf Γ (relationF h q b) 0) :
    Pf Γ (edge w r x) (2^238) := by
  have p := Z.upper.diagonal (r:=r) (pad vr (by decide))
  have l := Union.opening p
  have H' := Z.map l
  have a := carry l lim
  have k := carry l label
  rw [Head.limitAt,Line.rename_comp] at a
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at k
  have d := carry l desc
  have c := carry l cut
  have e := carry l qb
  rw [specMap] at d
  rw [Order.Compose.renCut] at c
  rw [Order.renameRelation] at e
  refine pad (p.elim (p:=edge w r x) (e:=2^237) ?_
    (of_decide_eq_true rfl)) (by decide)
  exact done (fireAtRecord (g:=0) (r:=r.succ) (x:=x.succ) (q:=q.succ) (E:=E.succ)
    H'.basis H'.fireData (carryLaw l law) k a d
    (carry l vq) (carryValid l vx) (carry l hit) c (carryEdge l rz) (carryEdge l rq) e p.opened)

end GeneralMix
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
