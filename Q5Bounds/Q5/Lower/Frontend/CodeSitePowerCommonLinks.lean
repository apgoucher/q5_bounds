import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonPublish
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonTags
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonRead

/-! Publication in the three tables, including the actual distinguished
starting point and the index picked in a good prefix. -/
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
open Source.Forcing.Realize (goodHead dcOrder allForceDC)
open GraphKit.Orders (carrierF edgeF coordinateF regularF)
open Prepared.Bearing.HeadSite (orderBody atCoordinate)
open private Order.Given Order.Given.mk Order.Given.pf Order.Given.size Order.Given.left
  Order.Given.right Order.Given.split Order.space from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
variable {C R κ : Fin n}
open Order.Compose (renReg ordOfReg)
open GraphKit.Orders (cutF relationF)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier diagonalCut)
open Force (checkAt)
open HeadForcing (Checks withCheck)
open Hierarchy.FirstHead
open Greatest.Permutation.Mixed (carryLaw)
variable {N X D : Fin n}
open HeadForcing.Dependent (Run atHead)
open HeadForcing.Dependent.Transition (params)
open HeadForcing.Dependent.Transition.Short (CheckedMoves)
open BoundedName (Table)
open Q5Bounds.Theory (ordinalFormula)
local notation "transition" => HeadForcing.Dependent.Transition.test
variable {B T : Fin n}
namespace QuotientRows
variable {L J E : Fin n} {Q : HF.Formula n}
open HeadForcing.Normal (Space Bounds withBounds withSpace)
variable {A : Args n} {k : Kind} {I : Fin n}
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open HeadForcing.Dependent (Link)
open HeadForcing.Dependent.Transition (link)
open HeadForcing.Dependent.Transition.Short (Admits Arc)
open HeadForcing.Dependent.Transition.Short.Inject (checkPairTight)
open Atoms.Equation (openOne)
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate checkAt

abbrev cost := 2^247+2^246+2^245+60000

theorem Names.active (h : Names Γ A X U B T) (paid : Receipt Γ)
    (O : Force.Preorder Γ A.head) (D : Foundation.Data Γ A.head)
    (space : Pf Γ (checkAt X A.w.carrier) 0) (vp : Pf Γ (Force.valid A.head p) 512)
    (hx : Pf Γ (Force.valid A.w x) 512) (cx : Pf Γ (checkAt c x) 0)
    (ok : Admits Γ A.head A.θ p x (2^246)) :
    Pf Γ (memAt A.head p c U) cost := by
  obtain ⟨J,sp,tab⟩ := h.domain
  exact pad (write tab sp paid O D vp space (pad hx (by decide)) cx
    (activePayload (A:=A) hx ok)) (by decide)

theorem Names.start (h : Names Γ A X U B T) (paid : Receipt Γ)
    (O : Force.Preorder Γ A.head) (D : Foundation.Data Γ A.head)
    (vp : Pf Γ (Force.valid A.head p) 512)
    (ca : Pf Γ (checkAt a i) 512) (cb : Pf Γ (checkAt b x) 512)
    (arc : Arc Γ A.head A.w A.w.carrier A.θ p i x (2^246)) :
    Pf Γ (Link A.head p B a b) cost := by
  refine pad (h.below.publish (d:=max (2^246) 512+180) paid O D vp arc.left arc.right ca cb ?_)
    (by decide)
  intro m Δ f j z o
  exact arcPayload (A:=A.map f) (arc.map j) o

theorem Names.decideAt (h : Names Γ A X U B T) (paid : Receipt Γ)
    (O : Force.Preorder Γ A.head) (D : Foundation.Data Γ A.head)
    (vp : Pf Γ (Force.valid A.head p) 512)
    (hi : Pf Γ (.mem i A.σ) 24) (hx : Pf Γ (Force.valid A.w x) 512)
    (ca : Pf Γ (checkAt a i) 512) (cb : Pf Γ (checkAt b x) 512)
    (ok : Pf Γ (ready A.w A.u A.σ A.y i x) 10) :
    Pf Γ (Link A.head p T a b) cost := by
  refine pad (h.decisions.publish (d:=608) paid O D vp (pad hi (by decide)) hx ca cb ?_)
    (by decide)
  intro m Δ f j z o
  have r := carry j ok
  rw [readyMap] at r
  exact decisionPayload (A:=A.map f) (carry j hi) (carryValid j hx) r o

/-- This also supplies the older, unoptimized posting contract. -/
theorem Names.post (h : Names Γ A X U B T) (paid : Receipt Γ)
    (O : Force.Preorder Γ A.head) :
    HeadForcing.Dependent.Transition.Short.Write Γ A.head A.w A.w.carrier A.θ B := by
  intro m Δ f j p x y vp arc l Θ g k z c o ck
  have jk := comp j k
  have code := arcPayload (A:=A.map (g ∘ f)) (arc.map k) o
  exact pad ((h.map jk).below.activeCode (paid.map jk) (O.map jk)
    (carryValid k vp) (carry k arc.left) (carry k arc.right) o ck code) (by decide)

end QuotientRows

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end

