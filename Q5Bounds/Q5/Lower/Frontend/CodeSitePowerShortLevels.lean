import Q5Bounds.Q5.Lower.Frontend.CodeSetFacts
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortJoin

/-! Active selectors project to the head and force the original tail below each mixed test. -/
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

open Order.Compose (ordOfReg stepCarry unpack regularAt stepSelf renCut renCoord renTest)
open Prepared.Bearing.HeadSite.Five.Mixing (Active Stage TriggerBasis nextStepOf spec specMap)
open Prepared.Bearing.HeadSite.Five.HistoryTable (atOrdinal)
open GraphKit.Orders (stepF regularF coordinateF dep_cut dep_step dep_in dep_con dep_fire inLevelF)
open Greatest.Permutation (cite)
open private Order.recordFits from Q5Bounds.Q5.Lower.Frontend.CodeOrderCompose
open private MixedHistory.Projected.inputs from Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMixFire
open private Common.lowRelation from Q5Bounds.Q5.Lower.Frontend.CodeSitePowerFullHead
open private Prepared.Bearing.Pin.existsAt from Q5Bounds.Q5.Lower.Frontend.ForcingBearingStep
open private Prepared.Bearing.HeadSite.Five.fixedLow Prepared.Bearing.HeadSite.Five.inRank
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
open private Decide.NameChild.existsLevel from Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {τ δ V G E L K₀ F k I J Z o ρ j' b' q' c' x' : Fin n}
namespace MixedHistory.Projected

open Prepared.Bearing.HeadSite.Five.Mixing (Prompt Response SupportData projectStep)
open Order.Compose.Joint (stepUp)
variable {μ Z₀ : Fin n}
attribute [local irreducible] stepF cutF regularF spec

/-- The three stages and the two cuts relevant to a mixed row. -/
structure Levels (Γ : List (HF.Formula n)) (g θ τ δ μ V M z b l r : Fin n) : Prop where
  low : Stage Γ g θ μ
  middle : Stage Γ g τ V
  top : Stage Γ g δ M
  early : Pf Γ (.mem θ τ) 0
  late : Pf Γ (.mem τ δ) 0
  coord : Pf Γ (coordinateF τ) 0
  first : Pf Γ (cutF b θ r) 0
  second : Pf Γ (cutF z τ l) 0
  test : Pf Γ (stepF g τ b l) 0
  diag : Pf Γ (stepF g τ b b) 0

theorem Levels.map (a : Levels Γ g θ τ δ μ V M z b l r) (j : Force.extend f Γ Δ) :
    Levels Δ (f g) (f θ) (f τ) (f δ) (f μ) (f V) (f M) (f z) (f b) (f l) (f r) := by
  have co := carry j a.coord
  have c := carry j a.first
  have d := carry j a.second
  rw [renCoord] at co
  rw [renCut] at c d
  exact ⟨a.low.map j,a.middle.map j,a.top.map j,carry j a.early,carry j a.late,
    co,c,d,stepCarry j a.test,stepCarry j a.diag⟩

theorem Levels.project (h : Levels Γ g θ τ δ μ V M z b l r)
    (carrier : Pf Γ (Order.describes carrierF C θ) 24)
    (v : Active Γ g C W θ E τ b j c q x) :
    Pf Γ (stepF g θ r q) (2^159) := by
  exact pad (with_facts i keep [sel := v.selector, low := v.below] => by
    have k := h.map i
    exact projectStep (s:=θ) (p:=q) (g:=g) (t:=b) (j:=r) k.low.ground
      (pad k.low.regular (by decide)) k.early k.coord (B:=C) (pad (keep carrier) (by decide))
      (get sel) (get low) k.first) (by decide)

theorem Levels.liftBase (h : Levels Γ g θ τ δ μ V M z b l r)
    (env : Order.Compose.Joint.Ordinals.Inputs Γ) (basis : TriggerBasis Ω Γ o)
    (carrier : Pf Γ (Order.describes carrierF C θ) 24) (law : Order.closed n Order.Change.law ∈ Γ)
    (read : ∀ {y}, Pf Γ (entry R q y) 512 → Pf Γ (stepF g θ q y) (2^228))
    (v : Active Γ g C W θ E τ b j c q x)
    (vb : Pf Γ (.mem b' C) 512) (qb : Pf Γ (entry R q b') 512) :
    Pf Γ (stepF g τ b b') (2^231) := by
  have rq := h.project carrier v
  have f := read qb
  have ref := ap (readCarrier (B:=C) (s:=θ) (pad carrier (by decide)) b').1 vb
  have g₀ := atOrdinal (x:=b') (y:=b') law
    (pad (ordOfReg h.low.frame.reg) (by decide)) (pad h.low.history (by decide))
    (pad ref (by decide))
  have rb := with_facts j _keep [first := rq, second := f] =>
    nextStepOf (basis.map j) (h.map j).low (r:=r) (a:=q) (p:=b') (get first) (get second)
  exact pad (with_facts k _keep [self := g₀, next := rb] => by
    have d := h.map k
    have env := env.map k
    exact stepUp (x:=b) (g:=g) (c:=r) (y:=b') env.ground
      (env.reverse (pad (ordOfReg d.low.frame.reg) (by decide))) d.low.frame.reg
      d.middle.frame.reg d.early d.middle.history d.diag
      (get self) ⟨pad d.first (by decide),small (dep_cut ..)⟩ (get next)) (by decide)

private theorem belowCore (h : Levels Γ g θ τ δ μ V M z b l r)
    (env : Order.Compose.Joint.Ordinals.Inputs Γ) (basis : TriggerBasis Ω Γ o)
    (carrier : Pf Γ (Order.describes carrierF C θ) 24) (lim : Pf Γ (Head.limitAt θ) 0)
    (desc : Pf Γ (spec z M v C W θ E) 0)
    (car : Pf Γ (Order.describes carrierF W δ) 0)
    (vq : Pf Γ (.mem q C) 0) (vx : Pf Γ (.mem x W) 0) (hit : Pf Γ (entry E q x) 0)
    (cx : Pf Γ (cutF x θ b') 0) (sel : Pf Γ (stepF g τ b q) 0)
    (base : Pf Γ (stepF g τ b b') 0) (sx : Pf Γ (cutF x τ Z) 0) :
    Pf Γ (stepF g τ b Z) (2^230) := by
  have data : SupportData Γ C W θ θ δ :=
    ⟨env,pad carrier (by decide),pad car (by decide),.inr rfl⟩
  have prompt : Prompt Γ g θ C W θ δ μ M z v E q x b' :=
    ⟨data,h.low,h.top,pad lim (by decide),desc,vq,vx,hit,cx⟩
  have response : Response Γ g θ C W θ δ μ M z v E q x b' τ V b l := by
    refine ⟨prompt,h.middle,h.second,h.test,sel,base,?_⟩
    intro m Δ f k j hj
    exact pad (Order.Compose.trans (ordOfReg (h.map k).top.frame.reg)
      (h.map k).late hj) (by decide)
  exact response.belowOf basis sx

theorem Levels.below (h : Levels Γ g θ τ δ μ V M z b l r)
    (env : Order.Compose.Joint.Ordinals.Inputs Γ) (basis : TriggerBasis Ω Γ o)
    (carrier : Pf Γ (Order.describes carrierF C θ) 24) (lim : Pf Γ (Head.limitAt θ) 0)
    (upper : Pf Γ (Order.describes carrierF W δ) 128)
    (law : Order.closed n Order.Change.law ∈ Γ)
    (read : ∀ {y}, Pf Γ (entry R q y) 512 → Pf Γ (stepF g θ q y) (2^228))
    (desc : Pf Γ (spec z M v C W θ E) 0)
    (act : Active Γ g C W θ E τ b j c q x)
    (adm : Admits Γ ⟨C,R,u⟩ θ q x 512)
    (sx : Pf Γ (cutF x τ Z) 0) : Pf Γ (stepF g τ b Z) (2^233) := by
  obtain ⟨b',cx,vb,qb⟩ := adm
  have base := h.liftBase env basis carrier law read act vb qb
  exact pad (with_facts i keep [car := upper, sel := act.selector, img := act.image,
      hit := act.linked, cut := cx, below := act.below, start := base] =>
    belowCore (x:=x) (v:=v) (q:=q) (b':=b') (Z:=Z) (E:=E)
      (h.map i) (env.map i) (basis.map i) (keep carrier) (keep lim) (keep desc)
      (get car) (get sel) (get img) (get hit) (get cut) (get below) (get start) (keep sx))
    (by decide)

end MixedHistory.Projected

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
