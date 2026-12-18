import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonRestrict
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTableStep

/-! # Lift any low refinement of a projection

Open the high diagonal once.  Change the history of the other edge
to that very witness before using the regular-head union theorem.
-/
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

open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open GraphKit.Orders (cutF stepF regularF dep_cut dep_step dep_relation relationF)
open Atoms.Equation (Unions)
open Measure.Pinned (joint)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {b g z : Fin n}

open private LowTag.Cut.readEdge from Q5Bounds.Q5.Lower.Frontend.CodeJointLowCompare
open private Order.spec from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderRead
open Greatest.Permutation.Mixed (carryLaw)
open Prepared.Bearing.HeadSite.Five.HistoryTable (atOrdinal)

private theorem diagonal (Z : Region Γ w θ H b M) (vr : Pf Γ (Force.valid w r) 512) :
    Hit Γ (ex (Order.witness b r r)) 513 := by
  have s : depth GraphKit.Orders.carrierF ≤ 420 := (dep_relation 1 0 0).trans (by decide)
  have k := (Order.spec Z.table.carrier r s).1
  rw [renameCarrier] at k
  exact ⟨ap k vr,small (dep_relation b r r)⟩

attribute [local irreducible] stepF regularF cutF history

private theorem synchronized (Z : Region Γ w θ H b M)
    (law : Order.closed n Order.Change.law ∈ Γ)
    (state : Hit Γ (Order.record g b r r) 0)
    (cut : Hit Γ (cutF r θ p) 24) (mem : Pf Γ (.mem a H) 48)
    (edgeAP : Pf Γ (edge w a p) 512) : Pf Γ (joint w r a) (2^226) := by
  let A := history g b
  let B := stepF g b r r
  let C := stepF g b a p
  have i : Force.extend id Γ (C :: B :: A :: Γ) := comp (Force.addContext Γ A)
    (comp (Force.addContext _ B) (Force.addContext _ C))
  have read := LowTag.Cut.readEdge (w:=w) Z.env.ground.equality Z.table edgeAP
  have step := atOrdinal law (pad (ordOfReg Z.hi.reg) (by decide))
    (pad state.left.pf (by decide)) (pad read (by decide))
  have h := (Z.map i).joinHigh (g:=g) (a:=a) (p:=p) (r:=r)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (cut.shiftCut i) (carry i mem)
  exact pad (((h.inlineProof (Order.extra B (Order.extra A step))).inlineProof
    (Order.extra A state.right.pf)).inlineProof state.left.pf) (by decide)

/-- Every small condition below a cut is compatible with the original
condition, including when the original lies strictly below the chosen
simultaneous refinement. -/
theorem Region.lift (Z : Region Γ w θ H b M) (law : Order.closed n Order.Change.law ∈ Γ)
    (vr : Pf Γ (Force.valid w r) 512)
    (cut : Hit Γ (cutF r θ p) 24) (mem : Pf Γ (.mem a H) 48)
    (edgeAP : Pf Γ (edge w a p) 512) : Pf Γ (joint w r a) (2^226+48) := by
  have z := diagonal Z vr
  have i := added (Order.witness b r r) Γ
  refine z.elim (p:=joint w r a) (e:=2^226) ?_ (of_decide_eq_true rfl)
  rw [jointMap]
  exact done (synchronized (g:=0) (Z.map i) (carryLaw i law) z.opened (cut.shiftCut i)
    (carry i mem) (carryEdge i edgeAP))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
