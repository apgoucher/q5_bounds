import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixRegion
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonUnion

/-! # Amalgamating a condition with a stronger initial cut -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix
open GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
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

open private Measure.Pinned.readStep from Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinJoint
open private Order.spec from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderRead
open Atoms.Equation (makeSet openOne)
open Order.Compose.Joint (Merge mergeAtHead)
open GraphKit.Orders (carrierF)
open Measure.Pinned (together)

private theorem emit (R : Region Γ w θ H b M) (h : Merge Γ g θ b x y c z) :
    Pf Γ (joint w x y) (2^200+600) := by
  have tq := h.below h.left (pad (unpack h.high).left.pf (by decide))
  have td := h.below h.right h.rankY
  have dd := h.limits.liftStep h.low h.rankY
  have tt := Measure.Pinned.readStep h.hist (Order.Compose.stepSelf tq)
  have left := R.upper.write (Measure.Pinned.readStep h.hist (Force.pad tq (by decide)))
    (Measure.Pinned.readStep h.hist (Force.pad h.high (by decide)))
  have right := R.upper.write (Measure.Pinned.readStep h.hist (Force.pad td (by decide)))
    (Measure.Pinned.readStep h.hist (Force.pad dd (by decide)))
  have a := (Order.spec R.upper.carrier z
    (show depth carrierF ≤ 420 from (dep_relation 1 0 0).trans (by decide))).2
  rw [Order.renameCarrier] at a
  have vt := Force.ap a tt
  have links := left.andI right (of_decide_eq_true rfl)
  have both := vt.andI links (of_decide_eq_true rfl)
  refine Force.pad (Deriv.exI (p:=together (w.map Fin.succ) 0 x.succ y.succ)
    z (d:=2^200+570) ?_ (of_decide_eq_true rfl)) (by decide)
  exact both

theorem Region.fuse (Z : Region Γ w θ H b M)
    (lt : Pf Γ (.mem θ b) 0) (hist : Pf Γ (history g b) 0)
    (hi : Pf Γ (stepF g b r r) 0) (lo : Pf Γ (stepF g θ a p) 0)
    (cut : Hit Γ (cutF r θ p) 24) :
    Pf Γ (joint w r a) (2^200+696) := by
  refine openOne (q:=joint w r a) (e:=2^200+648) (makeSet Z.pair r a)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Ξ i h
  rw [jointMap]
  refine openOne (q:=joint (w.map Fin.succ) r.succ a.succ)
    (e:=2^200+600) ((Z.un.map i).give 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Θ j u
  rw [jointMap]
  have k := comp i j
  have R := Z.map k
  have hs := carry k hist
  rw [renameHistory] at hs
  have s := stepCarry k hi
  have t := stepCarry k lo
  have support := Order.Compose.Joint.Ordinals.unionSupport (p:=1) (z:=0) R.env
    R.hi.reg (carry k lt) s t (carry j h) u
  have rev : Order.Compose.Joint.Reverse Θ θ.succ.succ :=
    R.env.reverse (pad (ordOfReg R.lo.reg) (by decide))
  exact emit R (mergeAtHead R.env.ground rev R.lo.reg R.hi.reg (carry k lt) hs s t
    (cut.shiftCut k).pf support)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix
end
