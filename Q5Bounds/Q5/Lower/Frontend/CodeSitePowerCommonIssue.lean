import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonRelease

/-! # From a hit for the ordinal index to the requested ground packet

The same joint extension is used for the two assignment histories.
Its existence is derived from the actual small edge in the hit.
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

open Order.Compose (small)
open Transversal (assigned assignedMap assignedSize)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {b g z h i σ j' : Fin n}

open Greatest.Permutation.Mixed (carryLaw)
open Measure.Pinned (joint)
open GraphKit.Orders (cutF)

theorem Dense.map (D : Dense Γ w y) (i : Force.extend f Γ Δ) :
    Dense Δ (w.map f) (f y) := fun k => D (comp i k)

attribute [local irreducible] settled covers ready assigned cutF

private theorem settledAt (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (A : Agreement Γ w σ) (D : Dense Γ w y)
    (ii : Pf Γ (.mem i σ) 48) (ju : Pf Γ (.mem j u) 48)
    (vq : Pf Γ (Force.valid w q) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rq : Pf Γ (edge w r q) 512)
    (vh : Pf Γ (Force.valid w h) 512) (mark : Pf Γ (assigned w σ h i j) 512)
    (va : Pf Γ (Force.valid w a) 512) (ah : Pf Γ (edge w a h) 512)
    (vs : Pf Γ (Force.valid w s) 512) (ok : Pf Γ (ready w u σ y i s) 512)
    (cv : Pf Γ (covers w q a s) 512)
    (u₀ : Pf Γ (joint w r a) (2^226+48)) :
    Pf Γ (settled w j y s) (2^247+48) := by
  have z := Hit.mk u₀ (show depth (joint w r a) ≤ 430 from of_decide_eq_true rfl)
  unfold joint at z
  have k := Union.opening z
  have t := z.opened
  unfold Measure.Pinned.together at t
  have vv := t.left.pf
  have base := O.map k
  have vq' := ap (ap (ap (ap (ap (base.trans q.succ r.succ 0)
    (carryValid k vq)) (carryValid k vr)) vv) t.right.left.pf) (carryEdge k rq)
  have vh' := ap (ap (ap (ap (ap (base.trans h.succ a.succ 0)
    (carryValid k vh)) (carryValid k va)) vv) t.right.right.pf) (carryEdge k ah)
  have cm := carry k mark
  have ct := carry k ok
  have cb := carry k cv
  rw [assignedMap] at cm
  rw [readyMap] at ct
  rw [coversMap] at cb
  have vs' := useCover cb (pad vv (by decide)) vq' t.right.right.pf
  refine z.elim (p:=settled w j y s) (e:=2^247) ?_ (small (settledSize ..))
  rw [settledMap]
  exact done (release (E.map k) base (Agreement.map A k) (Dense.map D k)
    (carry k ii) (carry k ju) (carryValid k vh) cm (carryValid k vs) ct
    (pad vv (by decide)) (pad vh' (by decide)) (pad vs' (by decide)))

private theorem issuePacket (aa : Pf Γ (.mem a H) 48)
    (va : Pf Γ (Force.valid w a) 512) (ea : Pf Γ (edge w a p) 512)
    (vs : Pf Γ (Force.valid w s) 512) (ok : Pf Γ (settled w j y s) (2^247+48))
    (cv : Pf Γ (covers w q a s) 512) :
    Pf Γ (choose w q y H j p) (2^247+160) := by
  have z : Goal Γ (choose w q y H j p) (2^247+160) := by
    unfold choose
    refine Goal.witness (d:=2^247+148) a ?_
    rw [Line.rename_ex]
    refine Goal.witness (d:=2^247+136) s ?_
    rw [packetMap,packetMap]
    exact (((done aa).leftRight (done va)).leftRight
      (((done ea).leftRight (done vs)).leftRight
        ((done ok).leftRight (done cv)))).raise (by decide)
  exact z (small (chooseSize ..))

theorem issue (Z : Region Γ w θ H b M) (law : Order.closed n Order.Change.law ∈ Γ)
    (O : Force.Preorder Γ w) (A : Agreement Γ w σ) (D : Dense Γ w y)
    (ii : Pf Γ (.mem i σ) 48) (ju : Pf Γ (.mem j u) 48)
    (vq : Pf Γ (Force.valid w q) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rq : Pf Γ (edge w r q) 512) (cut : Hit Γ (cutF r θ p) 24)
    (vp : Pf Γ (Force.valid w p) 512) (vh : Pf Γ (Force.valid w h) 512)
    (hp : Pf Γ (edge w h p) 512) (mark : Pf Γ (assigned w σ h i j) 512)
    (aa : Pf Γ (.mem a H) 48) (va : Pf Γ (Force.valid w a) 512)
    (ah : Pf Γ (edge w a h) 512) (vs : Pf Γ (Force.valid w s) 512)
    (ok : Pf Γ (ready w u σ y i s) 512) (cv : Pf Γ (covers w q a s) 512) :
    Pf Γ (choose w q y H j p) (2^247+2^239) := by
  let Q := edge w a p
  have k := Force.addContext Γ Q
  have low : Pf (Q :: Γ) Q 512 := get List.mem_cons_self
  have l := (Z.map k).lift (carryLaw k law) (carryValid k vr) (cut.shiftCut k)
    (carry k aa) low
  have yes := settledAt (Z.env.ground.equality.map k) (O.map k)
    (Agreement.map A k) (Dense.map D k) (carry k ii) (carry k ju)
    (carryValid k vq) (carryValid k vr) (carryEdge k rq)
    (carryValid k vh) (Order.extra Q mark) (carryValid k va) (carryEdge k ah)
    (carryValid k vs) (Order.extra Q ok) (Order.extra Q cv) l
  have v := issuePacket (w:=w) (carry k aa) (carryValid k va) low
    (carryValid k vs) yes (Order.extra Q cv)
  have tr := ap (ap (ap (ap (ap (O.trans p h a) vp) vh) va) ah) hp
  exact pad (v.inlineProof tr) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
