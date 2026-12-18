import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonRelease
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginStep
import Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowBound

/-! A row with an empty guard fires at the cut of any lower condition.
Use the very history on which the condition is reflexive. -/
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

open private Prepared.Bearing.HeadSite.Five.Mixing.guardRank
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginStep
open private Hierarchy.FirstHead.CheckLow.Build.emptySub
  from Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowBound

private theorem vacantFire (G : Ground Γ) (hs : Pf Γ (history g b) 0)
    (lt : Pf Γ (.mem σ b) 0) (co : Pf Γ (coordinateF σ) 0)
    (low : Pf Γ (stepF g σ t t) 0)
    (em : Pf Γ (empty z) 24) (hh : Pf Γ (hasF u σ i j z) 24) :
    Pf Γ (fires g u σ t i j) (2^121) := by
  have inc := Hierarchy.FirstHead.CheckLow.Build.emptySub em t
  have rank := Prepared.Bearing.HeadSite.Five.Mixing.guardRank G (pad (ordOfReg (regularAt co)) (by decide))
    (pad (unpack low).right.left.pf (by decide)) (pad inc (by decide))
  have smallStep := Order.Compose.Joint.shrink (pad low (by decide)) (pad inc (by decide)) rank
  have triple := ((Order.Compose.Joint.historyRow hs lt t z).right.ap smallStep).pf
  apply pad (d:=2^120+124) _ (by decide)
  refine Goal.witness (P:=andF (hasF u.succ σ.succ i.succ j.succ 0)
      (tripleF g.succ σ.succ t.succ 0)) (d:=2^120+112) z ?_ (small (dep_fire ..))
  rw [Line.rename_and,renHas,renTriple]
  exact ((done hh).leftRight (done triple)).raise (by decide)

private theorem fromEmpty (G : Ground Γ) (hs : Pf Γ (history g b) 0)
    (lt : Pf Γ (.mem σ b) 0) (co : Pf Γ (coordinateF σ) 0)
    (low : Pf Γ (stepF g σ t t) 0)
    (h : Hit Γ (ex (andF (empty 0) (hasF u.succ σ.succ i.succ j.succ 0))) 48) :
    Pf Γ (fires g u σ t i j) (2^121+48) := by
  have l := Union.opening h
  have h' := carry l hs
  have c' := carry l co
  rw [Order.renameHistory] at h'
  rw [renCoord] at c'
  refine h.elim (e:=2^121) ?_ (small (dep_fire ..))
  rw [renFire]
  exact done (vacantFire (G.map l) h' (carry l lt) c' (stepCarry l low)
    h.opened.left.pf h.opened.right.pf)

theorem assignedFire (Z : Region Γ w θ H b M)
    (law : Order.closed n Order.Change.law ∈ Γ)
    (hs : Pf Γ (history g b) 0)
    (lt : Pf Γ (.mem σ b) 0) (co : Pf Γ (coordinateF σ) 0)
    (low : Pf Γ (stepF g σ t t) 0)
    (test : Pf Γ (Order.Compose.test g r σ t) (2^101))
    (a : Pf Γ (assigned w σ r i j) (2^245+512)) :
    Pf Γ (fires g r σ t i j) (2^245+560) := by
  have v := Hit.mk a (small (assignedSize ..))
  unfold assigned at v
  have l := Union.opening v
  have h' := carry l hs
  have c' := carry l co
  have tt := carry l test
  rw [Order.renameHistory] at h'
  rw [renCoord] at c'
  rw [Order.Compose.renTest] at tt
  have G := (Z.map l).env.ground
  have read := LowTag.Cut.readEdge (w:=w.map Fin.succ) G.equality (Z.map l).table
    (q:=r.succ) (s:=0) (pad v.opened.right.left.pf (by decide))
  have edge := atOrdinal (carryLaw l law) (pad (ordOfReg (Z.map l).hi.reg) (by decide))
    (pad h' (by decide)) (pad read (by decide))
  have active := fromEmpty (u:=0) (i:=i.succ) (j:=j.succ) G h' (carry l lt) c'
    (stepCarry l low) v.opened.right.right
  have moved := Order.Compose.Joint.retain (evalAt edge (carry l lt) c' tt) active
  refine v.elim (e:=2^245+512) ?_ (small (dep_fire ..))
  rw [renFire]
  exact done (pad moved (by decide))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
