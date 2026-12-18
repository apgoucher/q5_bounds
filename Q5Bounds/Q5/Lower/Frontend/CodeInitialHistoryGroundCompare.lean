import Q5Bounds.Q5.Lower.Frontend.CodeSetFacts
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGroundRead
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryGroundLevels

/-! Two history entries below a common selector can be compared.
The start is treated separately. For other rows compare the two
indices, using functionality if the indices agree. -/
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

open HeadForcing.Dependent.Transition (refineHistory)
open Greatest.Permutation (cite)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (ordinalDown)
open private MixedHistory.Projected.shiftCheck MixedHistory.Projected.withReading
  from Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortReading
open private MixedHistory.Projected.casesAt from Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortCompare
attribute [local irreducible] checkAt Q5Bounds.Choice.SetForcing.Atomic.translate
variable {δ τ V I Z o ρ b' q' c' x' : Fin n}

theorem State.readAt (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512) (rq : Pf Γ (entry R r q) 512)
    (hit : Pf Γ (entry E q x) e)
    (initial : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (.eq (f t) (f x)) 0 → Pf Δ (checkAt (f D) (f x)) 512 → Pf Δ .bot d)
    (past : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ j J Y, Reading Δ ⟨f C,f R,f (w.names)⟩ (f i) (f v) (f s) (f r) j J (f x) Y →
      Pf Δ .bot d) :
    Pf Γ .bot (max e (max d (2^240))+65000) := by
  refine pad (h.inspect (d:=max d (2^240)+12) hit ?_ ?_) (by omega)
  · intro m Δ f j _ tx
    let P := checkAt (f D) (f x)
    have ck := MixedHistory.Projected.shiftCheck (h.query.zone.env.ground.equality.map j) tx
      (pad (carryCheck j h.query.point) (by decide))
    have ans := initial (comp j (Force.addContext Δ P)) (Order.extra P tx) (get List.mem_cons_self)
    exact pad (cite ck ((checkDepth ..).trans (by decide)) (of_decide_eq_true rfl) ans) (by omega)
  intro m Δ f j b k c J Y law
  refine pad (MixedHistory.Projected.withReading (d:=d) (A:=(⟨C,R,θ,w,θ,θ,θ⟩ : QuotientRows.Args n).map f)
    (h.query.rules.O.map j)
    (r:=f r) (q:=f q) (carry j vr) (carry j rq) law ?_ (carry j h.live)) (by omega)
  intro l Ξ g e' u'
  exact past (comp j e') (g b) (g J) (g Y) u'

private theorem starting (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512)
    (l : Reading Γ ⟨C,R,w.names⟩ i v s r j J x Y)
    (c : Pf Γ (checkAt D x') 512)
    (go : Reach Γ ⟨C,R,θ,w,θ,θ,θ⟩ r x x' (2^244)) :
    Pf Γ .bot (max (2^244) limit+30000) := by
  have rules' := h.query.rules
  have same := h.query.same
  have law := l.stepAt rules' h.live vr h.checked h.good
  exact pad (start go rules' h.read same vr (pad l.value (by decide))
    (pad c (by decide)) law) (by unfold limit; omega)

private theorem preceding (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512)
    (l : Reading Γ ⟨C,R,w.names⟩ i v s r j J x Y)
    (r' : Reading Γ ⟨C,R,w.names⟩ i v s r k I x' Z)
    (jk : Pf Γ (.mem j k) 0)
    (go : Reach Γ ⟨C,R,θ,w,θ,θ,θ⟩ r x' x (2^244)) :
    Pf Γ .bot (max (2^244) limit+31000) := by
  have rules' := h.query.rules
  have same := h.query.same
  have law := r'.stepAt rules' h.live vr h.checked h.good
  have act := Decide.Graph.realiseAt (⟨C,R,w.names⟩ : Site n) r rules'.E rules'.pair
    rules'.zero rules'.uniq r'.index (pad jk (by decide)) l.index
  have m := childMember rules'.A vr act
  exact pad (before go rules' h.read same vr (pad r'.value (by decide))
    (pad l.value (by decide)) (pad m (by decide)) (pad l.link (by decide)) law)
    (by unfold limit; omega)

private theorem duplicate (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512)
    (l : Reading Γ ⟨C,R,w.names⟩ i v s r j J x Y)
    (r' : Reading Γ ⟨C,R,w.names⟩ i v s r k I x' Z)
    (eq : Pf Γ (.eq j k) 0)
    (go : Reach Γ ⟨C,R,θ,w,θ,θ,θ⟩ r x x' (2^244)) :
    Pf Γ .bot (max (2^244) limit+31000) := by
  let P := checkAt J k
  have i' := Force.addContext Γ P
  have hj := h.map i'
  have rules' := hj.query.rules
  have same := hj.query.same
  have law := refineHistory rules'.O hj.live (Order.extra P vr)
    (pad (Order.extra P l.below) (by decide)) hj.history
  have a := Records.agree (j:=k) (J:=J) rules' same (Order.extra P vr)
    (pad law (by decide)) (get List.mem_cons_self) (Order.extra P r'.index)
    (Order.extra P l.value) (Order.extra P r'.value)
    (Order.extra P l.link) (Order.extra P r'.link)
  have ck := MixedHistory.Projected.shiftCheck h.query.zone.env.ground.equality eq l.index
  have b := a.inlineProof ck
  exact pad (Reach.identical go (h.query.rules)
    vr b) (by unfold limit; omega)

private theorem atTwo (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512)
    (l : Reading Γ ⟨C,R,w.names⟩ i v s r j J x Y)
    (r' : Reading Γ ⟨C,R,w.names⟩ i v s r k I x' Z)
    (lr : Reach Γ ⟨C,R,θ,w,θ,θ,θ⟩ r x x' (2^244))
    (rl : Reach Γ ⟨C,R,θ,w,θ,θ,θ⟩ r x' x (2^244)) :
    Pf Γ .bot (max (2^244) limit+32000) := by
  have ord := ordinalDown (Order.Compose.ordOfReg h.query.zone.lo.reg) h.length
  have u := Force.addContext Γ (ordinalFormula i)
  refine pad (cite (Q:=.bot) ord (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (MixedHistory.Projected.casesAt (d:=max (2^244) limit+31000) (i:=i) (j:=j) (k:=k)
      (h.map u).query.zone.env (get List.mem_cons_self)
      (Order.extra _ l.member) (Order.extra _ r'.member) ?_ ?_ ?_)) (by unfold limit; omega)
  · intro Δ b a'
    have v := comp u b
    exact preceding (h.map v) (carry v vr) (l.map v) (r'.map v) a' (rl.map v)
  · intro Δ b a'
    have v := comp u b
    exact preceding (h.map v) (carry v vr) (r'.map v) (l.map v) a' (lr.map v)
  · intro Δ b a'
    have v := comp u b
    exact duplicate (h.map v) (carry v vr) (l.map v) (r'.map v) a' (lr.map v)

private theorem withBase (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512) (rq : Pf Γ (entry R r q) 512)
    (hit : Pf Γ (entry E q x) e) (tx : Pf Γ (.eq t x') 0) (ck : Pf Γ (checkAt D x') 512)
    (go : Reach Γ ⟨C,R,θ,w,θ,θ,θ⟩ r x x' (2^244)) :
    Pf Γ .bot (max e (max (2^244) limit)+100000) := by
  refine pad (h.readAt (d:=max (2^244) limit+30000) vr rq hit ?_ ?_) (by unfold limit; omega)
  · intro m Δ f j eq _
    have a := (h.map j).query
    have E := a.zone.env.ground.equality
    have eq' := E.trans (E.symm eq) (carry j tx)
    exact pad (Reach.identical (go.map j) (a.rules)
      (carry j vr) eq') (by unfold limit; omega)
  intro m Δ f j b J Y l
  exact starting (h.map j) (carry j vr) l (carryCheck j ck) (go.map j)

private theorem withOrdinary (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512) (rq : Pf Γ (entry R r q) 512)
    (hit : Pf Γ (entry E q x) e)
    (row : Reading Γ ⟨C,R,w.names⟩ i v s r k I x' Z)
    (lr : Reach Γ ⟨C,R,θ,w,θ,θ,θ⟩ r x x' (2^244))
    (rl : Reach Γ ⟨C,R,θ,w,θ,θ,θ⟩ r x' x (2^244)) :
    Pf Γ .bot (max e (max (2^244) limit)+100000) := by
  refine pad (h.readAt (d:=max (2^244) limit+32000) vr rq hit ?_ ?_) (by unfold limit; omega)
  · intro m Δ f j _ ck
    exact pad (starting (h.map j) (carry j vr) (row.map j) ck (rl.map j)) (by omega)
  intro m Δ f j b J Y l
  exact atTwo (h.map j) (carry j vr) l (row.map j) (lr.map j) (rl.map j)

/-- Two selectors active below a common head always admit a comparison
tag in one direction at a refinement of that head. -/
theorem State.compare (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512)
    (rq : Pf Γ (entry R r q) 512) (rq' : Pf Γ (entry R r q') 512)
    (first : Pf Γ (entry E q x) e) (second : Pf Γ (entry E q' x') e)
    (lr : Reach Γ ⟨C,R,θ,w,θ,θ,θ⟩ r x x' (2^244))
    (rl : Reach Γ ⟨C,R,θ,w,θ,θ,θ⟩ r x' x (2^244)) :
    Pf Γ .bot (max e (max (2^244) limit)+170000) := by
  refine pad (h.readAt (d:=max e (max (2^244) limit)+100000) vr rq' second ?_ ?_)
    (by unfold limit; omega)
  · intro m Δ f j tx ck
    exact withBase (h.map j) (carry j vr) (carry j rq) (carry j first) tx ck (lr.map j)
  intro m Δ f j b J Y row
  exact withOrdinary (h.map j) (carry j vr) (carry j rq) (carry j first) row
    (lr.map j) (rl.map j)

open Order.Compose (ordOfReg stepCarry unpack regularAt stepSelf renCut renCoord renTest)
open Prepared.Bearing.HeadSite.Five.Mixing (Active Stage TriggerBasis nextStepOf spec specMap)
open Prepared.Bearing.HeadSite.Five.HistoryTable (atOrdinal)
open GraphKit.Orders (stepF coordinateF dep_cut dep_step dep_in dep_con dep_fire)
open private Order.recordFits from Q5Bounds.Q5.Lower.Frontend.CodeOrderCompose
open private Prepared.Bearing.Pin.existsAt from Q5Bounds.Q5.Lower.Frontend.ForcingBearingStep
open private Prepared.Bearing.HeadSite.Five.fixedLow Prepared.Bearing.HeadSite.Five.inRank
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
open private Decide.NameChild.existsLevel from Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open MixedHistory.Projected (Levels agreeRows doubleLift accept assumeStep joinSteps)

/-- Equality of outputs for two guards at the same coordinate. -/
def AgreementAt : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {w : Site n}
    {θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z},
    State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z →
      ∀ g τ b, Stage Γ g δ₀ M → Pf Γ (.mem τ δ₀) 0 → Pf Γ (coordinateF τ) 0 →
        Pf Γ (Order.Compose.test g z τ b) 0 →
        ∀ j c c' q x q' x', Active Γ g C w.carrier θ E τ b j c q x →
          Active Γ g C w.carrier θ E τ b j c' q' x' → Pf Γ (.eq c c') (limit+2^242)

open Prepared.Bearing.HeadSite.Five.Mixing (withCutAt)
open private Union.single from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead
variable {μ u' a' : Fin n}
attribute [local irreducible] stepF cutF regularF spec

private theorem denyLater (a : Input Γ w θ H δ₀ M t C R p D)
    (h : Levels Γ g θ τ δ₀ μ V M z b l r)
    (left : Active Γ g C w.carrier θ E τ b j c q x)
    (right : Active Γ g C w.carrier θ E τ b j c' q' x')
    (no : Pf Γ ((HF.Formula.eq c c').imp .bot) 96)
    (vr : Pf Γ (.mem s C) 512) (vh : Pf Γ (.mem u' C) 512)
    (sh : Pf Γ (entry R s u') 512)
    (cov : Pf Γ (covers w x u' x') 512)
    (ax : Pf Γ (stepF g δ₀ a' x) 0)
    (ab : Pf Γ (stepF g δ₀ a' b) 0)
    (as' : Pf Γ (stepF g δ₀ a' s) 0) :
    Pf Γ .bot (2^243+1) := by
  have ay := useHighTag a h.top ax as' vr vh sh left.image cov
  have eq := agreeRows a.zone.basis h.middle h.top h.late h.coord
    h.diag ab (pad ax (by decide)) ay left.firing right.firing
  exact pad (ap no eq) (by decide)

private theorem denySteps (a : Input Γ w θ H δ₀ M t C R p D)
    (h : Levels Γ g θ τ δ₀ μ V M z b l r)
    (left : Active Γ g C w.carrier θ E τ b j c q x)
    (right : Active Γ g C w.carrier θ E τ b j c' q' x')
    (no : Pf Γ ((HF.Formula.eq c c').imp .bot) 96)
    (vr : Pf Γ (.mem s C) 512) (sr : Pf Γ (entry R s r) 512)
    (vh : Pf Γ (.mem u' C) 512) (sh : Pf Γ (entry R s u') 512)
    (cov : Pf Γ (covers w x u' x') 512)
    (sx : Pf Γ (cutF x τ Z) 0) (low : Pf Γ (stepF g τ b Z) (2^233)) :
    Pf Γ .bot (2^243+1000) := by
  have self := ap ((a.zone.table.pre w.names).refl x) left.image
  let P := edge w x x
  have i := Force.addContext Γ P
  have top := atTop (q:=x) (r:=x) (a.map i) (h.map i).top (get List.mem_cons_self)
  have xx := top.inlineProof self
  have head := atHead a h.low sr
  refine pad (assumeStep (e:=2^243+900) xx ?_) (by decide)
  intro Δ k xx'
  refine pad (assumeStep (e:=2^243+800) (stepCarry k head) ?_) (by decide)
  intro Ξ j sr'
  have kj := comp k j
  refine pad (assumeStep (e:=2^243+700) (stepCarry kj low) ?_) (by decide)
  intro Θ u low'
  have e := comp kj u
  have v' := h.map e
  have a₀ := a.map e
  have c₀ := carry e sx
  rw [renCut] at c₀
  refine pad (doubleLift (d:=2^243+1) a₀.zone.env a₀.zone.pair a₀.zone.un
    a₀.zone.basis v'.low v'.middle v'.top v'.early v'.late
    v'.diag (stepCarry u sr') v'.first (stepCarry (comp j u) xx') low' c₀ ?_) (by decide)
  intro m Λ f m' z' zx zb zs
  have all := comp e m'
  exact denyLater (s:=f s) (u':=f u') (a':=z') (a.map all) (h.map all)
    (left.map all) (right.map all) (carry all no) (carry all vr) (carry all vh)
    (carry all sh) (carry all cov) zx zb zs

private theorem noTag (s₀ : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (h : Levels Γ g θ τ δ₀ μ V M z b l r)
    (left : Active Γ g C w.carrier θ E τ b j c q x)
    (right : Active Γ g C w.carrier θ E τ b j c' q' x')
    (no : Pf Γ ((HF.Formula.eq c c').imp .bot) 96) :
    Reach Γ ⟨C,R,θ,w,θ,θ,θ⟩ r x x' (2^244) := by
  intro m Δ f k t' u' vt tr vu tu cov
  have act := left.map k
  refine pad ((s₀.map k).admitsAt (q:=f q) (x:=f x) (d:=2^243+2^239)
    act.linked ?_) (by decide)
  intro n' Ξ g' j' adm
  have e := comp k j'
  have b' := h.map e
  have v' := Prepared.Bearing.Pin.existsAt b'.top.ground (pad b'.middle.regular (by decide))
    (pad b'.top.regular (by decide)) (pad b'.late (by decide)) (g' (f x))
  refine pad (withCutAt (Q:=.bot) (d:=2^243+1000) v' (of_decide_eq_true rfl) ?_) (by decide)
  intro o Λ g'' l' d' cut
  have j := comp j' l'
  have all := comp k j
  have levels := h.map all
  have w := s₀.map all
  have a' := left.map all
  have bx := levels.below w.query.zone.env
    w.query.zone.basis
    (pad w.query.base.carrier (by decide)) w.query.base.limit w.query.zone.upper.carrier w.query.zone.change
    (fun hit => atHead w.query levels.low hit) w.spec a' (Admits.map adm l') cut
  exact denySteps (s:=g'' (g' t')) (u':=g'' (g' u')) w.query levels a' (right.map all)
    (carry all no) (carry j vt) (carry j tr) (carry j vu) (carry j tu)
    (carry j cov) cut bx

private theorem dispute (s₀ : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (h : Levels Γ g θ τ δ₀ μ V M z b l r)
    (left : Active Γ g C w.carrier θ E τ b j c q x)
    (right : Active Γ g C w.carrier θ E τ b j c' q' x')
    (no : Pf Γ ((HF.Formula.eq c c').imp .bot) 0) :
    Pf Γ .bot (limit+180000) := by
  have a₀ := s₀.query
  let P := HF.Formula.eq c' c
  have flip : Pf Γ (P.imp .bot) 96 := by
    have eq : Pf (P :: Γ) P 0 := get List.mem_cons_self
    have yes := (a₀.zone.env.ground.equality.push P).symm eq
    exact (ap (Order.extra P no) yes).impI.enlarge (of_decide_eq_true rfl) (by decide)
  obtain ⟨vr,rq⟩ := toHead a₀ h.low left.selector (pad (h.project (pad a₀.base.carrier (by decide)) left) (by decide))
  have rr := (toHead a₀ h.low right.selector (pad (h.project (pad a₀.base.carrier (by decide)) right) (by decide))).2
  let A := HF.Formula.mem r C
  let L := entry R r q
  let R' := entry R r q'
  have k := comp (Force.addContext Γ A)
    (comp (Force.addContext _ L) (Force.addContext _ R'))
  have st := s₀.map k
  have v₀ := h.map k
  have l₀ := left.map k
  have r₀ := right.map k
  have out := st.compare (r:=r) (q:=q) (q':=q') (x:=x) (x':=x')
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) l₀.linked r₀.linked
    (noTag st v₀ l₀ r₀ (pad (carry k no) (by decide))) (noTag st v₀ r₀ l₀ (carry k flip))
  have one := cite (Q:=.bot) (Order.extra L (Order.extra A rr))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) out
  have two := cite (Q:=.bot) (Order.extra A rq) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) one
  exact pad (cite vr (of_decide_eq_true rfl) (of_decide_eq_true rfl) two)
    (by unfold limit; omega)

private theorem withTest (s₀ : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (lo : Stage Γ g θ μ) (mid : Stage Γ g τ V) (high : Stage Γ g δ₀ M)
    (st : Pf Γ (.mem θ τ) 0) (lt : Pf Γ (.mem τ δ₀) 0)
    (co : Pf Γ (coordinateF τ) 0) (sl : Pf Γ (cutF b θ r) 0)
    (test : Pf Γ (Order.Compose.test g z τ b) 0)
    (left : Active Γ g C w.carrier θ E τ b j c q x)
    (right : Active Γ g C w.carrier θ E τ b j c' q' x')
    (no : Pf Γ ((HF.Formula.eq c c').imp .bot) 0) :
    Pf Γ .bot (limit+181000) := by
  have h := Hit.mk test (small (Order.Compose.depthTest ..))
  unfold Order.Compose.test at h
  refine pad (Union.single (Q:=.bot) (d:=limit+180900) h (of_decide_eq_true rfl) ?_) (by omega)
  intro Δ k law _
  have step := ((Order.Compose.Joint.historyRow (high.map k).history
    (carry k lt) b.succ 0).left.ap law.right.pf).pf
  refine pad (assumeStep (e:=limit+180800) step ?_) (by unfold limit; omega)
  intro Ξ l' test'
  refine pad (assumeStep (e:=limit+180700) (stepSelf test') ?_) (by unfold limit; omega)
  intro Θ u' diag
  have ck := carry (comp l' u') law.left.pf
  rw [renCut] at ck
  refine pad (accept (e:=limit+180000) ck ((dep_cut ..).trans (by decide)) ?_)
    (by unfold limit; omega)
  intro p' cz
  have all := comp k (comp l' (comp u' p'))
  have st' := carry all st
  have lt' := carry all lt
  have co' := carry all co
  have sl' := carry all sl
  rw [renCoord] at co'
  rw [renCut] at sl'
  have test'' := stepCarry (comp u' p') test'
  have diag' := stepCarry p' diag
  have L : Levels _ g.succ θ.succ τ.succ δ₀.succ μ.succ V.succ M.succ
      z.succ b.succ 0 r.succ := ⟨lo.map all,mid.map all,high.map all,st',lt',co',
        sl',cz,test'',diag'⟩
  exact dispute (s₀.map all) L (left.map all) (right.map all) (carry all no)

private theorem atMiddle (s₀ : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (mid : Stage Γ g τ V) (high : Stage Γ g δ₀ M)
    (lt : Pf Γ (.mem τ δ₀) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g z τ b) 0)
    (left : Active Γ g C w.carrier θ E τ b j c q x)
    (right : Active Γ g C w.carrier θ E τ b j c' q' x')
    (no : Pf Γ ((HF.Formula.eq c c').imp .bot) 0) :
    Pf Γ .bot (limit+2^224) := by
  let P := HF.Formula.mem θ τ
  refine pad (accept (e:=limit+2^223) left.later (of_decide_eq_true rfl) ?_)
    (by unfold limit; omega)
  intro k early
  refine pad ((mid.map k).lower (Q:=.bot) (d:=limit+2^222)
    (η:=θ) (pad (Order.extra P s₀.query.zone.lo.reg) (by decide)) (pad early (by decide))
    (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f e Y lo st
  have ke := comp k e
  have c₀ := Prepared.Bearing.Pin.existsAt lo.ground (pad lo.regular (by decide))
    (pad (mid.map ke).regular (by decide)) (pad st (by decide)) (f b)
  refine pad (withCutAt (Q:=.bot) (d:=limit+181000) c₀ (of_decide_eq_true rfl) ?_) (by omega)
  intro o Ξ u b' r sl
  have all := comp ke b'
  have co' := carry all co
  have test' := carry all test
  rw [renCoord] at co'
  rw [Order.Compose.renTest] at test'
  have st' := carry b' st
  exact withTest (s₀.map all) (lo.map b') (mid.map all) (high.map all)
    st' (carry all lt) co' sl test' (left.map all) (right.map all) (carry all no)

theorem agreementAt : AgreementAt := by
  intro n Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z h
    g τ b high lt co test j c c' q x q' x' left right
  let N := (HF.Formula.eq c c').imp .bot
  have k := Force.addContext Γ N
  have out : Pf (N :: Γ) .bot (limit+2^224+4000) := by
    refine (high.map k).lower (Q:=.bot) (η:=τ) (d:=limit+2^224)
      (pad (Order.extra N (regularAt co)) (by decide))
      (pad (Order.extra N lt) (by decide)) (of_decide_eq_true rfl) ?_
    intro m Δ f r V mid time
    have all := comp k r
    have s := carry all co
    have t' := carry all test
    rw [renCoord] at s
    rw [Order.Compose.renTest] at t'
    exact atMiddle (h.map all) mid (high.map all) time s t'
      (left.map all) (right.map all) (get (r _ List.mem_cons_self))
  exact out.impI.classical.enlarge (of_decide_eq_true rfl) (by unfold limit; omega)

open GraphKit.Orders (dep_relation)
open Order.Compose (renRaw renIn)
open private Order.spec from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderRead
attribute [local irreducible] Order.history Order.Compose.raw

private theorem atRecord
    (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (old : Pf Γ (Order.Compose.raw z) 0) (rank : Pf Γ (inLevelF z δ₀) 0)
    (rec₀ : Hit Γ (Order.record g δ₀ t t) 0) :
    Pf Γ (Force.valid w z) (limit+2^243) := by
  exact pad (with_facts j keep [reg := h.query.zone.hi.reg, lev := h.query.zone.hi.lev,
      hist := rec₀.left.pf] => by
    have top : Stage _ g δ₀ M :=
      ⟨h.query.zone.env.ground.map j, get reg, get lev, get hist⟩
    have st := h.map j
    have data : MixedHistory.Projected.Meeting _ θ H δ₀ M C w.carrier v E z limit :=
      ⟨st.query.zone.lo,st.query.zone.env,st.query.zone.lt,pad st.query.base.carrier (by decide),
        st.query.zone.change,st.live,st.spec,st.cut,fun k => agreementAt (st.map k)⟩
    have step := data.step top (keep old) (keep rank)
    have result := Order.introduce (top.history.andI step (Order.recordFits g δ₀ z z))
    have sz : depth carrierF ≤ 420 := (dep_relation 1 0 0).trans (by decide)
    have get' := (Order.spec st.query.zone.upper.carrier z sz).2
    rw [Order.renameCarrier] at get'
    exact ap get' result) (by decide)

/-- Synchronize the mixed set with a history for the ambient order and
use its diagonal step to read membership in the high carrier. -/
theorem State.consistent (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (old : Pf Γ (Order.Compose.raw z) 0) (rank : Pf Γ (inLevelF z δ₀) 0) :
    Pf Γ (Force.valid w z) (limit+2^244) := by
  have q := h.query.zone.upper.diagonal h.query.live
  have j := Union.opening q
  have v' := carry j old
  have r' := carry j rank
  rw [renRaw] at v'
  rw [renIn] at r'
  refine pad (q.elim (p:=Force.valid w z) (e:=limit+2^243)
    ?_ (of_decide_eq_true rfl)) (by decide)
  exact done (atRecord (g:=0) (h.map j) v' r' q.opened)

private theorem compareFixed (h : Input Γ w θ H δ₀ M t C R p D)
    (desc : Pf Γ (spec z M v C w.carrier θ E) 0)
    (vq : Pf Γ (.mem q C) 0) (vx : Pf Γ (Force.valid w x) 0)
    (hit : Pf Γ (entry E q x) 0) (cut : Pf Γ (cutF x θ b) 0)
    (qb : Pf Γ (relationF δ₀ q b) 0) :
    Pf Γ (covers w z q x) (2^238+500) := by
  let W := w.map Fin.succ
  let Δ := edge W 0 q.succ :: edge W 0 z.succ :: Force.valid W 0 :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ h =>
    .tail _ (.tail _ (.tail _ (List.mem_map_of_mem h)))
  have d := carry i desc
  have c := carry i cut
  have e := carry i qb
  rw [specMap] at d
  rw [Order.Compose.renCut] at c
  rw [Order.renameRelation] at e
  have u := h.map i
  have a := generalFire (r:=0) (q:=q.succ) (x:=x.succ) (E:=E.succ)
    u.zone u.zone.change (pad u.base.carrier (by decide)) u.base.limit
    d (carry i vq) (carryValid i vx) (carry i hit) c
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) e
  exact pad ((done a).imp.imp.imp.all ((coversSize ..).trans (by decide))) (by decide)

private theorem compareAdmitted (h : Input Γ w θ H δ₀ M t C R p D)
    (desc : Pf Γ (spec z M v C w.carrier θ E) 0)
    (vq : Pf Γ (.mem q C) 512) (vx : Pf Γ (Force.valid w x) 512)
    (hit : Pf Γ (entry E q x) (2^240+900))
    (allowed : Admits Γ ⟨C,R,w.names⟩ θ q x 512) :
    Pf Γ (covers w z q x) (2^240+2^239) := by
  obtain ⟨b,cut,vb,link⟩ := allowed
  have rel := h.raiseRelation vq vb link
  exact pad (with_facts i keep [left := vq, right := vx, row := hit, bound := cut, link := rel] =>
    compareFixed (x:=x) (q:=q) (b:=b) (h.map i) (keep desc)
      (get left) (get right) (get row) (get bound) (get link)) (by decide)

theorem State.coversAll (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z) :
    Secures Γ w C E z := by
  intro m Δ f j q x vq vx hit
  let P := covers (w.map f) (f z) q x
  let N := P.imp .bot
  have k := Force.addContext Δ N
  have hn : Pf (N :: Δ) N 0 := get List.mem_cons_self
  have no : Pf (N :: Δ) .bot (max (2^240+900) (2^240+2^239+1) + 2^240) := by
    refine (h.map (comp j k)).admitsAt (q:=q) (x:=x) (Order.extra N hit) ?_
    intro l Ξ g e admissible
    have b := comp k e
    have a := h.map (comp j b)
    have u := carry b hit
    rw [Order.renameEntry] at u
    have ok := compareAdmitted (q:=g q) (x:=g x) a.query a.spec
      (carry b vq) (carryValid b vx) u admissible
    have p := carry e hn
    unfold N P at p
    rw [rename,coversMap] at p
    exact ap p ok
  have sm : depth P ≤ 90 := coversSize ..
  refine no.impI.classical.enlarge ?_ (by decide)
  simp only [N,price,depth,K]
  omega

end GeneralMix

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
