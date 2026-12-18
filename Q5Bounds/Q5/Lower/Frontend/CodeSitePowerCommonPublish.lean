import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonWrite
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortTag

/-! Publishing relation entries using a freshly checked pair, in the
actual table with both ground coordinates shared by the pair law. -/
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

theorem Relation.activeCode (h : Relation Γ A k I U) (paid : Receipt Γ)
    (O : Force.Preorder Γ A.head) (vp : Pf Γ (Force.valid A.head p) 512)
    (hi : Pf Γ (.mem i I) 512) (hx : Pf Γ (Force.valid A.w x) 512)
    (pair : Pf Γ (op i x z) 0) (cc : Pf Γ (checkAt c z) 0)
    (law : Pf Γ (payload k A p z) d) :
    Pf Γ (Atoms.EqLogic.active A.head p c U) (max d (2^245)+460) := by
  obtain ⟨L,V,H,Y,space,tab⟩ := h
  have bound : Pf Γ (.mem z L) 1536 := by
    let M := HF.Formula.mem i I
    let J := HF.Formula.mem x A.w.carrier
    have ext : Force.extend id Γ (J :: M :: Γ) :=
      Atoms.EqLogic.keep (fun _ h => .tail _ (.tail _ h))
    have u := space.pairs ext i x z
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
      (pad (Order.extra J (Order.extra M pair)) (by decide))
    exact (u.inlineProof (Order.extra M hx)).inlineProof hi
  exact activate tab space.tags paid O vp space.checked bound cc law

theorem Relation.publish (h : Relation Γ A k I U) (paid : Receipt Γ)
    (O : Force.Preorder Γ A.head) (D : Foundation.Data Γ A.head)
    (vp : Pf Γ (Force.valid A.head p) 512)
    (hi : Pf Γ (.mem i I) 512) (hx : Pf Γ (Force.valid A.w x) 512)
    (ca : Pf Γ (checkAt a i) 512) (cb : Pf Γ (checkAt b x) 512)
    (law : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ z, Pf Δ (op (f i) (f x) z) 0 →
      Pf Δ (payload k (A.map f) (f p) z) d) :
    Pf Γ (Link A.head p U a b) (max d (2^247+2^246+2^245+30000)+2000) := by
  have sz : depth (Link A.head p U a b) ≤ 256 :=
    (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2) p
      A.head.carrier A.head.order (three U a b)).trans (by decide +kernel)
  let budget := max d (2^247+2^246+2^245+30000)
  refine pad (openOne (e:=budget+1800) (Order.makePairs paid.basis.pair i x)
    (of_decide_eq_true rfl) sz ?_) (by unfold budget; omega)
  intro Δ j pr
  refine pad (withCheck (d:=budget+1600) (paid.checks.map j) 0
    (Order.room ((depth_rename ..).le.trans (sz.trans (by decide)))) ?_) (by omega)
  intro l Θ g u c cc
  rw [Line.rename_comp]
  unfold Link tr
  rw [renameAtomic,SetArithmetic.three_map]
  have ju := comp j u
  have v := carryValid ju vp
  have pair : Pf Θ (op (g i.succ) (g x.succ) (g 0)) 0 := carry u pr
  have p' := paid.map ju
  have chk := checkPairTight (D.map ju) p'.basis.ords.ground.equality (O.map ju)
    p'.basis.pair p'.zero p'.basis.unique v (carryCheck ju ca) (carryCheck ju cb)
    (pad cc (by decide)) (pad pair (by decide))
  have pp := pad chk (by decide : _ ≤ 2^247+2^246+2^245+30000)
  have use := (h.map ju).activeCode p' (O.map ju) v (carry ju hi)
    (carryValid ju hx) pair cc (law ju (g 0) pair)
  exact pad (link (D.map ju) (O.map ju) v pp (Decide.childMember (D.map ju) v use))
    (by unfold budget Force.T; omega)

end QuotientRows

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end

