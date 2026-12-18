import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonLinks
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionPreorder

/-! A ground refinement below the mixed lower bound is a legal next step.
Its ground code supplies both comparisons and the requested decision.
No transitivity principle for arbitrary forced comparison names is needed. -/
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

open Order.Compose (small)
open Transversal (assigned assignedMap assignedSize)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {b g z h i σ j' : Fin n}

open GraphKit.Orders (carrierF edgeF cutF relationF)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier rawOfMember)
open Prepared.Bearing.HeadSite.Five (cutOrder)
open private LowTag.Cut.readEdge from Q5Bounds.Q5.Lower.Frontend.CodeJointLowCompare
variable {C R κ N X D B T : Fin n}

open QuotientRows (Names cost)
open HeadForcing.Dependent (Link History)
open HeadForcing.Dependent.Transition (GoodAt StepAt)
open HeadForcing.Dependent.Transition.Short (Admits Arc Earlier issue CheckedMoves)
open GraphCollect.Assemble.Gap.Early.Index.DC.First (chainJoin)
open Force (checkAt)
variable {Y : Fin n}

private theorem groundedArc (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (vy : Pf Γ (Force.valid (targetSite α) x) 512) (vq : Pf Γ (.mem q C) 512)
    (cy : Pf Γ (cutF x θ q) 512) (qp : Pf Γ (entry R q p) (2^240))
    (below : Pf Γ (edge (targetSite α) x t) (2^245)) :
    Arc Γ ⟨C,R,α 16⟩ (targetSite α) (targetSite α).carrier θ q x t (2^246) := by
  refine ⟨vy,h.live,⟨q,cy,vq,pad (ap (h.order.refl q) vq) (by decide)⟩,
    ⟨p,pad h.start.cut.desc.pf (by decide),h.start.low,pad qp (by decide)⟩,?_⟩
  intro m Δ f j r vr ry _
  exact pad (chainJoin ((Union.preorderAt h.scope).map j)
    (carryValid j h.live) (carryValid j vy) vr ry (carryEdge j below)) (by decide)

theorem Query.next (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (names : Names Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ X U B T)
    (hi : Pf Γ (.mem i σ) 24) (ca : Pf Γ (checkAt a i) 24)
    (vq : Pf Γ (.mem q C) 512) (qp : Pf Γ (entry R q p) (2^240))
    (vx : Pf Γ (Force.valid (targetSite α) x) 512) (cx : Pf Γ (cutF x θ q) 512)
    (xt : Pf Γ (edge (targetSite α) x t) (2^245))
    (hit : Pf Γ (ready (targetSite α) u σ y i x) 10)
    (ck : Pf Γ (checkAt Y x) 0)
    (past : Earlier Γ ⟨C,R,α 16⟩ q a s B Y QuotientRows.cost) :
    Pf Γ (memAt ⟨C,R,α 16⟩ q Y X) moveBudget ∧
    Pf Γ (StepAt ⟨C,R,α 16⟩ q a s Y U B T D) moveBudget := by
  have m := HeadForcing.putCheck (w:=⟨C,R,α 16⟩) (p:=q) h.zone.env.ground.equality
    h.zone.pair h.paid.zero h.paid.basis.unique h.start.space vx ck
  have down := groundedArc h vx vq cx qp xt
  have act := names.active h.paid h.order h.data h.start.space vq vx ck down.first
  have l := names.start h.paid h.order h.data vq
    (pad ck (by decide)) (pad h.start.point (by decide)) down
  have r := names.decideAt h.paid h.order h.data vq hi vx (pad ca (by decide))
    (pad ck (by decide)) hit
  exact ⟨pad (Decide.childMember h.data vq m) (by decide),
    pad (HeadForcing.Dependent.Transition.Short.issue (s:=s) (i:=a) (B:=B) (y:=Y)
      h.data h.order vq act l r past)
      (by decide)⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end

