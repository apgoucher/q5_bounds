import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryPayments
import Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowRoster

/-! # Order access at the second stage

The original order frame retains the distinguished final height. For
the earlier graph site, the carrier and edge descriptions suffice.
The diagonal already bounds every valid condition at this level. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode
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

open private Order.spec from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderRead
open private Order.putBody from Q5Bounds.Q5.Lower.Frontend.CodeSetOrder
open private LowTag.Cut.decode from Q5Bounds.Q5.Lower.Frontend.CodeJointLowCompare

structure Region (Γ : List (HF.Formula n)) (w : Site n) (b M : Fin n) : Prop where
  lo : CheckRank.Frame Γ b M
  env : Order.Compose.Joint.Ordinals.Inputs Γ
  pair : pairLaw n ∈ Γ
  un : Unions Γ
  table : SiteAt Γ w.carrier w.order b

theorem Region.map (Z : Region Γ w b M) (i : Force.extend f Γ Δ) :
    Region Δ (w.map f) (f b) (f M) :=
  ⟨Z.lo.map i,Z.env.map i,Graph.carryPair i Z.pair,Z.un.map i,Z.table.map i⟩

theorem Region.carrier (Z : Region Γ w b M) :
    Pf Γ (describes GraphKit.Orders.carrierF w.carrier b) 128 :=
  pad Z.table.carrier (by decide)

theorem Region.edges (Z : Region Γ w b M) :
    Pf Γ (describes GraphKit.Orders.edgeF w.order b) 128 :=
  pad Z.table.order (by decide)

theorem Region.diagonal (Z : Region Γ w b M) (vr : Pf Γ (Force.valid w r) 512) :
    Hit Γ (ex (Order.witness b r r)) 513 := by
  have s : depth GraphKit.Orders.carrierF ≤ 420 := (dep_relation 1 0 0).trans (by decide)
  have k := (Order.spec Z.carrier r s).1
  rw [renameCarrier] at k
  exact ⟨ap k vr,small (dep_relation b r r)⟩

theorem Region.write (a : Region Γ w s M)
    (pq : Pf Γ (relationF s p q) d) (qq : Pf Γ (relationF s q q) d) :
    Pf Γ (entry w.order p q) (max d 512 + 256) := by
  let uv := ordered p.succ q.succ 0
  let Δ := uv :: Γ.map (rename Fin.succ)
  have pp := Force.carry (added uv Γ) pq
  have vv := Force.carry (added uv Γ) qq
  rw [renameRelation] at pp vv
  have ord : Pf Δ uv 0 := get List.mem_cons_self
  have t := (Order.spec (a.map (added uv Γ)).edges 0 GraphKit.Orders.dep_edge).2
  rw [renameEdge] at t
  have edge := ap t (Order.putBody ord pp vv)
  have label := ord.andI edge (of_decide_eq_true rfl)
  have z := label.exFresh (of_decide_eq_true rfl)
  exact pad ((makePairs a.pair p q).exE (q:=entry w.order p q) z (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by omega)

theorem Region.readEdge (o : Region Γ w b M)
    (h : Pf Γ (Force.edge w q s) 512) :
    Pf Γ (relationF b q s) 5318 := by
  let P := andF (VonNeumannArithmetic.ordered q.succ s.succ 0) (.mem 0 w.order.succ)
  let Q := Order.body b.succ 0
  have hit : Hit Γ (ex P) 512 := ⟨h,of_decide_eq_true rfl⟩
  have t := (Order.spec (o.map (added P Γ)).edges 0 GraphKit.Orders.dep_edge).1
  rw [renameEdge] at t
  have r : Hit (P :: Γ.map (rename Fin.succ)) (ex (ex Q)) 155 :=
    ⟨ap t hit.opened.right.pf,(bodyDepth ..).trans (by decide)⟩
  have f := comp (added (ex Q) (P :: Γ.map (rename Fin.succ))) (added Q _)
  have ord := carry f hit.opened.left.pf
  rw [renameOrdered] at ord
  have l := r.opened.opened
  have u := LowTag.Cut.decode ((o.env.ground.equality.next P).map f) (b:=b.succ.succ.succ)
    ord l.left.pf l.right.left.pf
  refine hit.elim (e:=5270) ?_ (small (dep_relation ..))
  rw [renameRelation]
  refine r.elim (e:=5222) ?_
  rw [renameRelation]
  refine r.opened.elim (e:=5174) ?_
  rw [renameRelation]
  exact done u

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage
end
