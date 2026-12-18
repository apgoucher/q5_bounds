import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGroundState
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixFire

/-! # Comparing selections across the two local orders

Pass an early relation to the upper level by the identity cut. For
an active pair of rows project a common condition down to the head.
Lifting and two successive unions then give a common extension at
which the two guard tests can be read together.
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

open Order.Compose (raw depthRaw level)
open Q5Bounds.Frontend.SetProof.Order (extra)
open GroundRules (Ready Rule)
open Prepared.Bearing.HeadSite.Five.Mixing (spec)
open GraphKit.Orders (inLevelF regularF)
open HeadForcing.Dependent.Transition (carryHistory carryPrefix)

open HeadForcing.Dependent.Transition.Short (Rules Read sameMap)
open GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion (SiteAt)
open MixedHistory
open MixedHistory.Projected (Image Reading Reach Secures)
variable {δ₀ F₀ G E L K₀ F k J : Fin n}

namespace GeneralMix

open Order.Compose (ordOfReg stepCarry unpack regularAt stepSelf renCut renCoord renTest)
open Prepared.Bearing.HeadSite.Five.Mixing (Active Stage TriggerBasis nextStepOf spec specMap)
open Prepared.Bearing.HeadSite.Five.HistoryTable (atOrdinal)
open GraphKit.Orders (stepF coordinateF dep_cut dep_step dep_in dep_con dep_fire)
open Greatest.Permutation (cite)
open private Order.recordFits from Q5Bounds.Q5.Lower.Frontend.CodeOrderCompose
open private Prepared.Bearing.Pin.existsAt from Q5Bounds.Q5.Lower.Frontend.ForcingBearingStep
open private Prepared.Bearing.HeadSite.Five.fixedLow Prepared.Bearing.HeadSite.Five.inRank
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
open private Decide.NameChild.existsLevel from Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {τ δ V I Z o ρ b' q' c' x' : Fin n}
open MixedHistory.Projected (accept assumeStep joinSteps)

theorem Input.lower (h : Input Γ w θ H δ₀ M t C R p D) :
    GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Coverage.Region Γ ⟨C,R,w.names⟩ θ H :=
  ⟨h.zone.lo,h.zone.env,h.zone.pair,h.zone.un,h.base⟩

open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Greatest.Permutation.Mixed (carryLaw)
open GraphKit.Orders (dep_relation)
open private LowTag.Cut.identity from Q5Bounds.Q5.Lower.Frontend.CodeJointLowRows
open Order.Compose.Joint (crossBounds stepUp highLevel)

theorem Input.raiseRelation (h : Input Γ w θ H δ₀ M t C R p D)
    (va : Pf Γ (.mem a C) 512) (vv : Pf Γ (.mem v C) 512)
    (link : Pf Γ (entry R a v) 512) : Pf Γ (relationF δ₀ a v) (2^229+48) := by
  have st := h.zone.upper.diagonal h.live
  have l := Union.opening st
  have k := h.map l
  have q := k.base
  have desc (x : Fin n) (e : Pf Γ (.mem x C) 512) :=
    pad (ap (readCarrier (s:=θ.succ) (B:=C.succ) (pad q.carrier (by decide)) x.succ).1
      (carry l e)) (show 513 ≤ 5318 by decide)
  have lo := Common.headSmall k.zone.lo (pad k.base.carrier (by decide)) (carry l va)
  let P := HF.Formula.mem a.succ H.succ
  have cut := LowTag.Cut.identity (s:=a.succ) (k.cut.map (Force.addContext _ P))
    (get List.mem_cons_self)
  refine st.elim (e:=2^229) ?_ (small (dep_relation ..))
  rw [renameRelation]
  exact done (Common.raiseAt (g:=0) (t:=t.succ) k.zone.lo k.zone.hi k.zone.env k.zone.lt
    k.zone.change st.opened
    (desc a va) (desc v vv) (k.lower.readEdge (carry l link))
    (pad (cut.inlineProof lo) (by decide)))

theorem atHead (h : Input Γ w θ H δ₀ M t C R p D)
    (top : Stage Γ g θ V) (hit : Pf Γ (entry R q r) 512) :
    Pf Γ (stepF g θ q r) (2^228) := by
  have k := h.lower.readEdge hit
  exact pad (atOrdinal h.zone.change (pad (ordOfReg top.frame.reg) (by decide))
    (pad top.history (by decide)) (pad k (by decide))) (by decide)

theorem atTop (h : Input Γ w θ H δ₀ M t C R p D)
    (top : Stage Γ g δ₀ M) (hit : Pf Γ (edge w q r) 512) :
    Pf Γ (stepF g δ₀ q r) (2^228) := by
  have k := h.zone.upper.readEdge hit
  exact pad (atOrdinal h.zone.change (pad (ordOfReg top.frame.reg) (by decide))
    (pad top.history (by decide)) (pad k (by decide))) (by decide)

theorem toHead (h : Input Γ w θ H δ₀ M t C R p D)
    (bot : Stage Γ g θ V) (vq : Pf Γ (.mem q C) 12500)
    (hq : Pf Γ (stepF g θ r q) (2^160)) :
    Pf Γ (.mem r C) (2^200) ∧ Pf Γ (entry R r q) (2^200) := by
  have diag := Order.introduce (bot.history.andI (stepSelf hq) (Order.recordFits g θ r r))
  have val := ap (readCarrier (s:=θ) (B:=C) (pad h.base.carrier (by decide)) r).2 diag
  have rel := Order.introduce (bot.history.andI hq (Order.recordFits g θ r q))
  have low := ap (readCarrier (s:=θ) (B:=C) (pad h.base.carrier (by decide)) q).1 vq
  let P := Order.describes edgeF R θ
  have write := Order.Compose.Joint.Ordinals.writeAt (D:=R) (s:=θ)
    (d:=2^175) (get (u:=P) List.mem_cons_self) (.tail P h.zone.pair)
    (pad (Order.extra P rel) (by decide)) (pad (Order.extra P low) (by decide))
  exact ⟨pad val (by decide),pad (write.inlineProof h.base.order) (by decide)⟩

attribute [local irreducible] stepF cutF regularF spec

open private Order.spec from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderRead

private theorem highValid (h : Input Γ w θ H δ₀ M t C R p D)
    (high : Stage Γ g δ₀ M) (ax : Pf Γ (stepF g δ₀ a x) 0) :
    Pf Γ (Force.valid w a) 1024 := by
  have diag := Order.introduce (high.history.andI (stepSelf ax) (Order.recordFits g δ₀ a a))
  have sz : depth carrierF ≤ 420 := (GraphKit.Orders.dep_relation 1 0 0).trans (by decide)
  have k := (Order.spec h.zone.upper.carrier a sz).2
  rw [Order.renameCarrier] at k
  exact pad (ap k diag) (by decide)

private theorem highEdge (h : Input Γ w θ H δ₀ M t C R p D)
    (high : Stage Γ g δ₀ M) (vx : Pf Γ (Force.valid w x) 12500)
    (ax : Pf Γ (stepF g δ₀ a x) 0) :
    Pf Γ (edge w a x) 17000 := by
  have rel := Order.introduce (high.history.andI ax (Order.recordFits g δ₀ a x))
  have sz : depth carrierF ≤ 420 := (GraphKit.Orders.dep_relation 1 0 0).trans (by decide)
  have k := (Order.spec h.zone.upper.carrier x sz).1
  rw [Order.renameCarrier] at k
  exact pad (h.zone.upper.write (pad rel (by decide : _ ≤ 15000))
    (pad (ap k vx) (by decide))) (by decide)

private theorem highTag (h : Input Γ w θ H δ₀ M t C R p D)
    (high : Stage Γ g δ₀ M) (ar : Pf Γ (stepF g δ₀ a r) 0)
    (vr : Pf Γ (.mem r C) 512) (vb : Pf Γ (.mem b C) 512) (rb : Pf Γ (entry R r b) 512) :
    Pf Γ (edge w a b) (2^240) := by
  let P := entry R b b
  have i := Force.addContext Γ P
  have diag := (h.map i).raiseRelation (Order.extra P vb) (Order.extra P vb)
    (get List.mem_cons_self)
  have d := diag.inlineProof (ap (h.rules.O.refl b) vb)
  have rel := h.raiseRelation vr vb rb
  let Q := relationF δ₀ r b
  let L := stepF g δ₀ r b
  have j := Force.addContext Γ Q
  have step := atOrdinal (Greatest.Permutation.Mixed.carryLaw j h.zone.change)
    (pad (ordOfReg (high.map j).frame.reg) (by decide))
    (pad (high.map j).history (by decide)) (x:=r) (y:=b) (get List.mem_cons_self)
  have k := Force.addContext Γ L
  have past := nextStepOf ((h.map k).zone.basis)
    (high.map k) (pad (Order.extra L ar) (by decide)) (p:=b) (get List.mem_cons_self)
  have step' := past.inlineProof (step.inlineProof rel)
  have edge := Order.introduce (high.history.andI step' (Order.recordFits g δ₀ a b))
  exact pad (h.zone.upper.write (pad edge (by decide : _ ≤ 2^239))
    (pad d (by decide))) (by decide)

theorem useHighTag (h : Input Γ w θ H δ₀ M t C R p D)
    (high : Stage Γ g δ₀ M) (ax : Pf Γ (stepF g δ₀ a x) 0)
    (ar : Pf Γ (stepF g δ₀ a r) 0)
    (vr : Pf Γ (.mem r C) 512) (vb : Pf Γ (.mem b C) 512) (rb : Pf Γ (entry R r b) 512)
    (vx : Pf Γ (Force.valid w x) 12500)
    (cov : Pf Γ (covers w x b x') 512) :
    Pf Γ (stepF g δ₀ a x') (2^241) := by
  have va := highValid h high ax
  have xa := highEdge h high vx ax
  have ba := highTag h high ar vr vb rb
  let P := Force.valid w a
  let Q := edge w a x'
  have hit := useCover (Order.extra P cov) (v:=a) (get List.mem_cons_self)
    (Order.extra P xa) (Order.extra P ba)
  have j := Force.addContext Γ Q
  have ans := atTop (q:=a) (r:=x') (h.map j) (high.map j) (get List.mem_cons_self)
  exact pad (ans.inlineProof (hit.inlineProof va)) (by decide)

end GeneralMix

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
