import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonFire
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonHistory
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonLift

/-! Assignment agreement below a high condition uses its actual cut.
The two rows may come from arbitrary, distinct witnesses above it. -/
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
open Q5Bounds.Frontend.SetProof.Order (extra)
variable {C R κ N X D B T : Fin n}

open GraphKit.Orders (stepF regularF dep_cut dep_step dep_con dep_fire coordinateF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (hasF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Greatest.Permutation.Mixed (carryLaw)
open Prepared.Bearing.HeadSite.Five.HistoryTable (atOrdinal)
variable {k : Fin n}

open private Order.Compose.introduceTest from Q5Bounds.Q5.Lower.Frontend.CodeComposeTrigger
open private Common.diagonal from Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonLift

private theorem equalAtCut (Z : Region Γ w θ H b M)
    (law : Order.closed n Order.Change.law ∈ Γ)
    (hs : Pf Γ (history g b) 0) (step : Pf Γ (stepF g b r r) 0)
    (lt : Pf Γ (.mem σ b) 0) (co : Pf Γ (coordinateF σ) 0)
    (sl : Pf Γ (cutF r σ t) 0)
    (a : Pf Γ (assigned w σ r i j) (2^245+512))
    (a' : Pf Γ (assigned w σ r i k) (2^245+512)) :
    Pf Γ (.eq j k) (2^245+2^102) := by
  have low := Prepared.Bearing.HeadSite.PinBuild.stepCut Z.env.ground
    (pad (regularAt co) (by decide)) (pad Z.hi.reg (by decide)) lt step
    ⟨pad sl (by decide),small (dep_cut ..)⟩
  let P := stepF g σ t t
  have e := Force.addContext Γ P
  have triple := ((Order.Compose.Joint.historyRow hs lt t t).right.ap low).pf
  have ts : Pf Γ (Order.Compose.test g r σ t) (2^101) :=
    pad (Order.Compose.introduceTest sl triple) (by decide)
  have act (j' : Fin n) := assignedFire (r:=r) (σ:=σ) (g:=g) (b:=b) (i:=i) (j:=j')
    (w:=w) (Z.map e) (carryLaw e law) (Order.extra P hs) (Order.extra P lt)
    (Order.extra P co) (t:=t) (get List.mem_cons_self) (Order.extra P ts)
  have u := act j (Order.extra P a)
  have v := act k (Order.extra P a')
  have con := evalAt step lt co ts
  have w' := ((Hit.mk (Order.extra P con) (small (dep_con ..))).atSlot i).atSlot j
  exact pad ((((w'.left.ap u).atSlot k).ap v).pf.inlineProof low) (by decide)

private theorem equalAtStep (Z : Region Γ w θ H b M)
    (law : Order.closed n Order.Change.law ∈ Γ)
    (hs : Pf Γ (history g b) 0) (step : Pf Γ (stepF g b r r) 0)
    (lt : Pf Γ (.mem σ b) 0) (co : Pf Γ (coordinateF σ) 0)
    (a : Pf Γ (assigned w σ r i j) (2^245+512))
    (a' : Pf Γ (assigned w σ r i k) (2^245+512)) :
    Pf Γ (.eq j k) (2^245+2^102+48) := by
  have sl := Order.Compose.cut Z.env.ground (unpack step).left.pf lt co r
  have h := Hit.mk sl (by rw [depth_ex]; have := dep_cut r.succ σ.succ 0; omega)
  have l := Union.opening h
  have h' := carry l hs
  have c' := carry l co
  rw [Order.renameHistory] at h'
  rw [renCoord] at c'
  refine h.elim (p:=.eq j k) (e:=2^245+2^102) ?_ (of_decide_eq_true rfl)
  exact done (equalAtCut (i:=i.succ) (j:=j.succ) (k:=k.succ) (Z.map l) (carryLaw l law)
    h' (stepCarry l step) (carry l lt) c' h.opened.pf (carry l a) (carry l a'))

private theorem equalInHistory (Z : Region Γ w θ H b M)
    (law : Order.closed n Order.Change.law ∈ Γ)
    (state : Hit Γ (Order.record g b r r) 0)
    (lt : Pf Γ (.mem σ b) 78) (co : Pf Γ (coordinateF σ) 0)
    (a : Pf Γ (assigned w σ r i j) (2^245+512))
    (a' : Pf Γ (assigned w σ r i k) (2^245+512)) :
    Pf Γ (.eq j k) (2^245+2^103) := by
  let A := history g b
  let B := stepF g b r r
  let C := HF.Formula.mem σ b
  have e : Force.extend id Γ (C :: B :: A :: Γ) := comp (Force.addContext Γ A)
    (comp (Force.addContext _ B) (Force.addContext _ C))
  have out := equalAtStep (r:=r) (g:=g) (i:=i) (j:=j) (k:=k) (σ:=σ) (w:=w)
    (Z.map e) (carryLaw e law) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (Order.extra C (Order.extra B (Order.extra A co)))
    (Order.extra C (Order.extra B (Order.extra A a)))
    (Order.extra C (Order.extra B (Order.extra A a')))
  exact pad (((out.inlineProof (Order.extra B (Order.extra A lt))).inlineProof
    (Order.extra A state.right.pf)).inlineProof state.left.pf) (by decide)

theorem Region.agreement (Z : Region Γ w θ H b M)
    (law : Order.closed n Order.Change.law ∈ Γ)
    (lt : Pf Γ (.mem σ θ) 0) (co : Pf Γ (coordinateF σ) 0) :
    Agreement Γ w σ := by
  intro m Δ f e r i j k vr _ a a'
  have h := Common.diagonal (Z.map e) vr
  have l := Union.opening h
  have c' := carry (comp e l) co
  rw [renCoord] at c'
  have below := Order.Compose.trans (ordOfReg Z.hi.reg) Z.lt lt
  apply pad (d:=2^245+2^103+48) _ (by decide)
  refine h.elim (p:=.eq j k) (e:=2^245+2^103) ?_ (of_decide_eq_true rfl)
  exact done (equalInHistory (g:=0) (r:=r.succ) (i:=i.succ) (j:=j.succ) (k:=k.succ)
    (Z.map (comp e l)) (carryLaw (comp e l) law) h.opened (carry (comp e l) below)
    c' (carry l a) (carry l a'))

theorem Query.agreement (h : Query Ω Γ α θ H u β M t y σ C R κ p X D) :
    Agreement Γ (targetSite α) σ :=
  h.zone.agreement h.law h.slice.below h.slice.coord

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
