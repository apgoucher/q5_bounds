import Q5Bounds.Q5.Lower.Frontend.CodeSetFacts
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerBase
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerFullHead

/-! # Firing a projected history row

A common refinement of the mixture and its selector also refines the
low cut of the chosen value. Synchronize the three order tests with
one history before applying the ordinary trigger. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded small level ordOfReg)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Prepared.Bearing.HeadSite.Five.Mixing (TriggerInputs Prompt Stage spec specMap SupportData TriggerBasis nextStepOf)
open Prepared.Bearing.HeadSite.Five.HistoryTable (atOrdinal)
open GraphKit.Orders (carrierF edgeF cutF relationF stepF regularF)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private LowTag.Cut.readEdge from Q5Bounds.Q5.Lower.Frontend.CodeJointLowCompare
open private Common.diagonal from Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonLift
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
open private Order.recordFits from Q5Bounds.Q5.Lower.Frontend.CodeOrderCompose
open Greatest.Permutation.Mixed (carryLaw)
open HeadForcing.Dependent.Transition.Short (Admits)
namespace MixedHistory.Projected
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
  {b g z h i σ C R κ N X D B T Y G E L K₀ F o : Fin n}

open Prepared (shiftSlots localAt)

private theorem inputs (h : Query Ω Γ α θ H u β M t y σ C R κ p X D) :
    TriggerInputs (Prepared.Bearing.HeadSite.Five.initial (site Ω)) Γ (α 18) := by
  let Λ := target (site Ω)
  have j₁ : Force.extend (shiftSlots 1 5) Λ (localAt Λ Prepared.Bearing.HeadSite.R) :=
    fun _ k => .tail _ (.tail _ (List.mem_map_of_mem (.tail _ k)))
  have j₂ : Force.extend (shiftSlots 6 8) (localAt Λ Prepared.Bearing.HeadSite.R)
      (Prepared.Bearing.HeadSite.diagram Λ) := fun _ k => .tail _ (List.mem_map_of_mem k)
  have j₃ : Force.extend (shiftSlots 14 5) (Prepared.Bearing.HeadSite.diagram Λ) (expanded Λ) :=
    fun _ k => .tail _ (List.mem_map_of_mem k)
  have j := comp j₁ (comp j₂ (comp j₃ h.scope))
  intro P hP
  have r : P ∈ Λ := hP
  have a := j _ r
  rw [show ((α ∘ shiftSlots 14 5) ∘ shiftSlots 6 8) ∘ shiftSlots 1 5 =
    (fun _ : Fin 1 => α 18) from funext (Fin.cases rfl (fun x => x.elim0))] at a
  exact a

attribute [local irreducible] stepF regularF cutF Order.history

/-- Only the carrier, both comparison directions and the two regular
stages are used. The upper stage need not satisfy the final-height test. -/
structure FireData (Γ : List (HF.Formula n)) (w : Site n) (θ H h M : Fin n) : Prop where
  lo : CheckRank.Frame Γ θ H
  hi : CheckRank.Frame Γ h M
  env : Order.Compose.Joint.Ordinals.Inputs Γ
  lt : Pf Γ (.mem θ h) 24
  carrier : Pf Γ (Order.describes carrierF w.carrier h) 128
  read : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {a b}, Pf Δ (edge (w.map f) a b) 512 → Pf Δ (relationF (f h) a b) 5318
  write : ∀ {m d} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {a b}, Pf Δ (relationF (f h) a b) d → Pf Δ (relationF (f h) b b) d →
      Pf Δ (edge (w.map f) a b) (max d 512 + 256)

theorem FireData.map (Z : FireData Γ w θ H h M) (i : Force.extend f Γ Δ) :
    FireData Δ (w.map f) (f θ) (f H) (f h) (f M) := by
  have a := carry i Z.carrier
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at a
  exact ⟨Z.lo.map i,Z.hi.map i,Z.env.map i,carry i Z.lt,a,
    fun j => Z.read (comp i j), fun j => Z.write (comp i j)⟩

theorem fireData (Z : Region Γ w θ H h M) : FireData Γ w θ H h M :=
  ⟨Z.lo,Z.hi,Z.env,Z.lt,Z.table.carrier,
   fun {_ _ f} i => LowTag.Cut.readEdge (w:=w.map f) (Z.map i).env.ground.equality (Z.map i).table,
   fun i => (Z.map i).table.write (Z.map i).pair⟩

private theorem atPrompt (S : TriggerBasis Ω Γ o)
    (Z : FireData Γ w θ H h M) (law : Order.closed n Order.Change.law ∈ Γ)
    (P : Prompt Γ g θ C w.carrier θ h Y M z v E q x b)
    (rz : Pf Γ (edge w r z) 0) (rq : Pf Γ (edge w r q) 0)
    (qb : Pf Γ (relationF h q b) 0) : Pf Γ (edge w r x) (2^235) := by
  have step {a c} (rel : Pf Γ (relationF h a c) 7300) :=
    atOrdinal law (pad (ordOfReg Z.hi.reg) (by decide)) (pad P.top.history (by decide)) rel
  have keep : Force.extend id Γ Γ := Atoms.EqLogic.keep fun _ t => t
  have read {a} (tag : Pf Γ (edge w r a) 0) :=
    step (a:=r) (c:=a) (pad (Z.read keep (a:=r) (b:=a) (pad tag (by decide))) (by decide))
  have a₂ := with_facts i _keep [zstep := read rz, qstep := read rq,
      bstep := step (pad qb (by decide))] =>
    let base := nextStepOf (TriggerBasis.map S i) (P.top.map i) (r:=r) (a:=q) (p:=b)
      (get qstep) (get bstep)
    with_facts k up [rstep := base] =>
      let j := comp i k
      (P.map j).triggerStepOf (t:=r) (TriggerBasis.map S j)
        (up (get zstep)) (up (get qstep)) (get rstep)
  have rel := Order.introduce (P.top.history.andI a₂ (Order.recordFits g h r x))
  have diag := ap (Prepared.Bearing.HeadSite.PinBuild.readCarrier P.data.target x).1 P.hy
  exact pad (Z.write keep rel (pad diag (by decide))) (by decide)

private theorem atStage (S : TriggerBasis Ω Γ o)
    (Z : FireData Γ w θ H h M) (law : Order.closed n Order.Change.law ∈ Γ)
    (support : SupportData Γ C w.carrier θ θ h)
    (lim : Pf Γ (Head.limitAt θ) 0) (top : Stage Γ g h M)
    (desc : Pf Γ (spec z M v C w.carrier θ E) 0)
    (vq : Pf Γ (.mem q C) 0) (vx : Pf Γ (Force.valid w x) 0)
    (hit : Pf Γ (entry E q x) 0) (cut : Pf Γ (cutF x θ b) 0)
    (rz : Pf Γ (edge w r z) 0) (rq : Pf Γ (edge w r q) 0)
    (qb : Pf Γ (relationF h q b) 0) : Pf Γ (edge w r x) (2^236) := by
  refine pad (top.lower (Q:=edge w r x) (η:=θ) (d:=2^235) (pad Z.lo.reg (by decide))
    (pad Z.lt (by decide)) (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i Y bot _
  have a := carry i lim
  have c := carry i cut
  have u := carry i desc
  rw [Head.limitAt,Line.rename_comp] at a
  rw [Order.Compose.renCut] at c
  rw [specMap] at u
  have P : Prompt Δ (f g) (f θ) (f C) (f w.carrier) (f θ) (f h) Y (f M) (f z)
      (f v) (f E) (f q) (f x) (f b) :=
    ⟨support.map i,bot,top.map i,pad a (by decide),u,carry i vq,carryValid i vx,carry i hit,c⟩
  have e := carry i qb
  rw [Order.renameRelation] at e
  exact atPrompt (TriggerBasis.map S i) (Z.map i) (carryLaw i law) P
    (carryEdge i rz) (carryEdge i rq) e

theorem fireAtRecord (S : TriggerBasis Ω Γ o)
    (Z : FireData Γ w θ H h M) (law : Order.closed n Order.Change.law ∈ Γ)
    (label : Pf Γ (Order.describes carrierF C θ) 24)
    (lim : Pf Γ (Head.limitAt θ) 0)
    (desc : Pf Γ (spec z M v C w.carrier θ E) 0)
    (vq : Pf Γ (.mem q C) 0) (vx : Pf Γ (Force.valid w x) 0)
    (hit : Pf Γ (entry E q x) 0) (cut : Pf Γ (cutF x θ b) 0)
    (rz : Pf Γ (edge w r z) 0) (rq : Pf Γ (edge w r q) 0)
    (qb : Pf Γ (relationF h q b) 0)
    (rec₀ : Hit Γ (Order.record g h r r) 0) : Pf Γ (edge w r x) (2^237) := by
  exact pad (with_facts i put [reg := Z.hi.reg, lev := Z.hi.lev,
      hist := rec₀.left.pf, right := Z.carrier] =>
    let top : Stage _ g h M := ⟨Z.env.ground.map i, get reg, get lev, get hist⟩
    let sup : SupportData _ C w.carrier θ θ h :=
      ⟨Z.env.map i,pad (put label) (by decide),get right,.inr rfl⟩
    atStage (w:=w) (TriggerBasis.map S i) (Z.map i) (carryLaw i law)
      sup (put lim) top (put desc) (put vq) (put vx) (put hit) (put cut) (put rz) (put rq) (put qb))
    (by decide)

/-- A single history for an arbitrary valuation, recovered from its
diagonal in the high order. No new history table is required. -/
theorem fireAt (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (desc : Pf Γ (spec z M v C (α 14) θ E) 0)
    (vq : Pf Γ (.mem q C) 0) (vx : Pf Γ (Force.valid (targetSite α) x) 0)
    (hit : Pf Γ (entry E q x) 0) (cut : Pf Γ (cutF x θ b) 0)
    (vr : Pf Γ (Force.valid (targetSite α) r) 0)
    (rz : Pf Γ (edge (targetSite α) r z) 0) (rq : Pf Γ (edge (targetSite α) r q) 0)
    (qb : Pf Γ (relationF (α 11) q b) 0) :
    Pf Γ (edge (targetSite α) r x) (2^238) := by
  have p := Common.diagonal (r:=r) h.zone (pad vr (by decide))
  have l := Union.opening p
  have H' := h.map l
  have d := carry l desc
  have c := carry l cut
  have e := carry l qb
  rw [specMap] at d
  rw [Order.Compose.renCut] at c
  rw [Order.renameRelation] at e
  refine pad (p.elim (p:=edge (targetSite α) r x) (e:=2^237) ?_
    (of_decide_eq_true rfl)) (by decide)
  exact done (fireAtRecord (g:=0) (r:=r.succ) (x:=x.succ) (q:=q.succ) (E:=E.succ)
    (TriggerInputs.basis (inputs H')) (fireData H'.zone) H'.law H'.slice.choice.carrier H'.slice.limit d
    (carry l vq) (carryValid l vx) (carry l hit) c (carryEdge l rz) (carryEdge l rq) e p.opened)

end MixedHistory.Projected
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
