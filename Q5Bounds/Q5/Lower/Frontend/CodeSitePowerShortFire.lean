import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortJoin

/-! Two lifts and agreement at the projection of a common extension. -/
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
open Prepared.Bearing.HeadSite.Five.Mixing (Active Stage TriggerBasis nextStepOf TriggerInputs nextStepAt spec specMap)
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

open Order.Compose (evalAt renFire)
open Order.Compose.Joint (historyRow makeFire retain)
open Prepared.Bearing.HeadSite.Five (orderedStep)
open Prepared.Bearing.HeadSite.Five.Mixing (openFiring withCutAt)
open private Order.Compose.introduceTest from Q5Bounds.Q5.Lower.Frontend.CodeComposeTrigger
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
attribute [local irreducible] stepF cutF regularF

private theorem follows (env : TriggerBasis Ω Γ o)
    (mid : Stage Γ g τ V) (high : Stage Γ g δ M)
    (lt : Pf Γ (.mem τ δ) 0)
    (db : Pf Γ (stepF g τ r b) 64)
    (hit : Pf Γ (fires g x τ b i c) 0) : Pf Γ (fires g x τ r i c) (2^226) := by
  refine pad (openFiring (Q:=fires g x τ r i c) (d:=2^225+200)
    hit (small (dep_fire ..)) ?_) (by decide)
  intro m Δ f j w a mem row tag
  rw [renFire]
  have l := carry j lt
  have t := high.map j
  have h := ((historyRow t.history l (f b) a).left.ap tag).pf
  have ra := nextStepOf (TriggerBasis.map env j) (mid.map j)
    (stepCarry j db) (pad h (by decide))
  let P := tripleF (f g) (f τ) (f r) a
  have tid := ((historyRow t.history l (f r) a).right.ap ra).pf
  have fr := makeFire (g:=f g) (r:=f r) (a:=a) (Order.extra P mem)
    (Order.extra P row) (get List.mem_cons_self)
  exact pad (fr.inlineProof tid) (by decide)

private theorem followAt (env : TriggerBasis Ω Γ o)
    (mid : Stage Γ g τ V) (high : Stage Γ g δ M)
    (lt : Pf Γ (.mem τ δ) 0)
    (db : Pf Γ (stepF g τ r b) (2^159))
    (hit : Pf Γ (fires g x τ b i c) (2^121)) :
    Pf Γ (fires g x τ r i c) (2^227) := by
  let P := stepF g τ r b
  let Q := fires g x τ b i c
  have j := comp (Force.addContext Γ P) (Force.addContext _ Q)
  have fr := follows (x:=x) (b:=b) (r:=r) (i:=i) (c:=c)
    (TriggerBasis.map env j) (mid.map j) (high.map j) (carry j lt)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad ((fr.inlineProof (Order.extra P hit)).inlineProof db) (by decide)

private theorem agreeAtCut (env : TriggerBasis Ω Γ o)
    (mid : Stage Γ g τ V) (high : Stage Γ g δ M)
    (lt : Pf Γ (.mem τ δ) 0) (co : Pf Γ (coordinateF τ) 0)
    (bb : Pf Γ (stepF g τ b b) 0)
    (ab : Pf Γ (stepF g δ a b) 0) (sl : Pf Γ (cutF a τ r) 0)
    (ax : Pf Γ (stepF g δ a x) (2^241)) (ay : Pf Γ (stepF g δ a y) (2^241))
    (left : Pf Γ (fires g x τ b i c) (2^121))
    (right : Pf Γ (fires g y τ b i c') (2^121)) :
    Pf Γ (.eq c c') (2^242) := by
  have raw := (unpack bb).right.right.left
  have fixed := Prepared.Bearing.HeadSite.Five.fixedLow high.ground
    (pad (ordOfReg mid.frame.reg) (by decide))
    (pad (unpack bb).left.pf (by decide))
  let P := cutF b τ b
  have j := Force.addContext Γ P
  have step := orderedStep (g:=g) (t:=τ) (s:=δ) (x:=a) (y:=b) (a:=r) (b:=b)
    (high.map j).ground (pad (mid.map j).regular (by decide))
    (pad (high.map j).regular (by decide)) (Order.extra P lt) (Order.extra P ab)
    ((raw.under P).pad (by decide))
    ⟨pad (Order.extra P sl) (by decide),small (dep_cut ..)⟩
    ⟨get List.mem_cons_self,small (dep_cut ..)⟩
  have db : Pf Γ (stepF g τ r b) (2^159) := pad (step.inlineProof fixed) (by decide)
  have block := ((historyRow high.history lt r r).right.ap (stepSelf db)).pf
  have test := Order.Compose.introduceTest sl block
  have ones := evalAt ax lt co test
  have others := evalAt ay lt co test
  have a' := retain ones (followAt env mid high lt db left)
  have b' := retain others (followAt env mid high lt db right)
  have w := ((Hit.mk ones (small (dep_con ..))).atSlot i).atSlot c
  exact pad (((w.left.ap a').atSlot c').ap b').pf (by decide)

/-- Row agreement is tested at the projection of the final common extension.
Both old guards remain active at that stronger condition. -/
theorem agreeRows (env : TriggerBasis Ω Γ o)
    (mid : Stage Γ g τ V) (high : Stage Γ g δ M)
    (lt : Pf Γ (.mem τ δ) 0) (co : Pf Γ (coordinateF τ) 0)
    (bb : Pf Γ (stepF g τ b b) 0) (ab : Pf Γ (stepF g δ a b) 0)
    (ax : Pf Γ (stepF g δ a x) (2^241)) (ay : Pf Γ (stepF g δ a y) (2^241))
    (left : Pf Γ (fires g x τ b i c) (2^121))
    (right : Pf Γ (fires g y τ b i c') (2^121)) :
    Pf Γ (.eq c c') (2^243) := by
  have c₀ := Order.Compose.cut high.ground (unpack ab).left.pf lt co a
  refine pad (withCutAt (Q:=.eq c c') (d:=2^242) (pad c₀ (by decide))
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f k r sl
  have co' := carry k co
  rw [renCoord] at co'
  have fl := carry k left
  have fr := carry k right
  rw [renFire] at fl fr
  exact agreeAtCut (TriggerBasis.map env k) (mid.map k) (high.map k)
    (carry k lt) co' (stepCarry k bb) (stepCarry k ab) sl
    (stepCarry k ax) (stepCarry k ay) fl fr

open Order.Compose.Joint (shrink)
open Atoms.Equation (Unions)

private theorem includeStep
    (high : Stage Γ g δ M) (lt : Pf Γ (.mem τ δ) 0)
    (bv : Pf Γ (stepF g τ b x) 0) (ab : Pf Γ (stepF g δ a b) 0)
    (sub : Pf Γ (Order.Compose.sub x b) 256) :
    Pf Γ (stepF g δ a x) (2^121) := by
  have rank := Order.Compose.mono high.ground (ordOfReg high.frame.reg)
    (Decide.NameChild.existsLevel (unpack ab).left.pf) lt (unpack bv).right.left.pf
  exact pad (shrink (pad ab (by decide)) (pad sub (by decide)) (pad rank (by decide))) (by decide)

/-- First join b to r below the low cut. The union of their rows
lies below b, hence below the middle cut of x. The second union
joins this refinement with x. The two inclusions from the first join
are retained to recover the high comparisons with b and r. -/
theorem doubleLift (env : Order.Compose.Joint.Ordinals.Inputs Γ)
    (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ) (scope : TriggerBasis Ω Γ o)
    (lo : Stage Γ g θ H) (mid : Stage Γ g τ V) (high : Stage Γ g δ M)
    (st : Pf Γ (.mem θ τ) 0) (lt : Pf Γ (.mem τ δ) 0)
    (bb : Pf Γ (stepF g τ b b) 0) (rc : Pf Γ (stepF g θ r c) 0)
    (cb : Pf Γ (cutF b θ c) 0)
    (xx : Pf Γ (stepF g δ x x) 0) (by' : Pf Γ (stepF g τ b y) 0)
    (cx : Pf Γ (cutF x τ y) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ a, Pf Δ (stepF (f g) (f δ) a (f x)) 0 →
        Pf Δ (stepF (f g) (f δ) a (f b)) 0 →
        Pf Δ (stepF (f g) (f δ) a (f r)) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^226)+500) := by
  refine pad (joinSteps (d:=max d (2^226)+330) env pair un lo mid st bb rc cb ?_) (by omega)
  intro m Δ f j t tb tr sb sr
  have u := nextStepOf (TriggerBasis.map scope j) (mid.map j)
    (pad tb (by decide)) (pad (stepCarry j by') (by decide))
  refine pad (assumeStep (e:=max d (2^226)+300) u ?_) (by omega)
  intro Ξ k ty
  have jk := comp j k
  have ck := carry jk cx
  rw [renCut] at ck
  have ii := env.map jk
  refine pad (joinSteps (d:=max d (2^226)+100) ii (Decide.Graph.carryPair jk pair)
    (un.map jk) (mid.map jk) (high.map jk) (carry jk lt) (stepCarry jk xx) ty ck ?_) (by omega)
  intro l Λ u h a ax at' _ _
  have v := comp k h
  have all := comp j v
  have su := carry v sb
  have sw := carry v sr
  rw [Order.Compose.renSub] at su sw
  have tb' := stepCarry v tb
  have tr' := stepCarry v tr
  have ab := includeStep (high.map all) (carry all lt) tb' at' su
  have ar := includeStep (high.map all) (carry all lt) tr' at' sw
  refine pad (assumeStep (e:=max d (2^121)+3) ab ?_) (by omega)
  intro _ k' z
  refine pad (assumeStep (e:=d) (stepCarry k' ar) ?_) (by omega)
  intro _ u' z'
  exact go (comp all (comp k' u')) a (stepCarry (comp k' u') ax) (stepCarry u' z) z'

open private Order.spec from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderRead

private theorem highValid (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (high : Stage Γ g (α 11) M) (ax : Pf Γ (stepF g (α 11) a x) 0) :
    Pf Γ (Force.valid (targetSite α) a) 1024 := by
  have diag := Order.introduce (high.history.andI (stepSelf ax) (Order.recordFits g (α 11) a a))
  have sz : depth carrierF ≤ 420 := (GraphKit.Orders.dep_relation 1 0 0).trans (by decide)
  have k := (Order.spec h.zone.table.carrier a sz).2
  rw [Order.renameCarrier] at k
  exact pad (ap k diag) (by decide)

private theorem highEdge (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (high : Stage Γ g (α 11) M) (vx : Pf Γ (Force.valid (targetSite α) x) 12500)
    (ax : Pf Γ (stepF g (α 11) a x) 0) :
    Pf Γ (edge (targetSite α) a x) 17000 := by
  have rel := Order.introduce (high.history.andI ax (Order.recordFits g (α 11) a x))
  have sz : depth carrierF ≤ 420 := (GraphKit.Orders.dep_relation 1 0 0).trans (by decide)
  have k := (Order.spec h.zone.table.carrier x sz).1
  rw [Order.renameCarrier] at k
  exact pad (h.zone.table.write h.zone.pair (pad rel (by decide : _ ≤ 15000))
    (pad (ap k vx) (by decide))) (by decide)

private theorem highTag (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (high : Stage Γ g (α 11) M) (ar : Pf Γ (stepF g (α 11) a r) 0)
    (vr : Pf Γ (.mem r C) 512) (vb : Pf Γ (.mem b C) 512) (rb : Pf Γ (entry R r b) 512) :
    Pf Γ (edge (targetSite α) a b) (2^240) := by
  let P := entry R b b
  have i := Force.addContext Γ P
  have diag := (h.map i).raiseRelation (Order.extra P vb) (Order.extra P vb)
    (get List.mem_cons_self)
  have d := diag.inlineProof (ap (h.order.refl b) vb)
  have rel := h.raiseRelation vr vb rb
  let Q := relationF (α 11) r b
  let L := stepF g (α 11) r b
  have j := Force.addContext Γ Q
  have step := atOrdinal (Greatest.Permutation.Mixed.carryLaw j h.law)
    (pad (ordOfReg (high.map j).frame.reg) (by decide))
    (pad (high.map j).history (by decide)) (x:=r) (y:=b) (get List.mem_cons_self)
  have k := Force.addContext Γ L
  have past := nextStepAt (TriggerInputs.map (MixedHistory.Projected.inputs h) k)
    (high.map k) (pad (Order.extra L ar) (by decide)) (p:=b) (get List.mem_cons_self)
  have step' := past.inlineProof (step.inlineProof rel)
  have edge := Order.introduce (high.history.andI step' (Order.recordFits g (α 11) a b))
  exact pad (h.zone.table.write h.zone.pair (pad edge (by decide : _ ≤ 2^239))
    (pad d (by decide))) (by decide)

theorem useHighTag (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (high : Stage Γ g (α 11) M) (ax : Pf Γ (stepF g (α 11) a x) 0)
    (ar : Pf Γ (stepF g (α 11) a r) 0)
    (vr : Pf Γ (.mem r C) 512) (vb : Pf Γ (.mem b C) 512) (rb : Pf Γ (entry R r b) 512)
    (vx : Pf Γ (Force.valid (targetSite α) x) 12500)
    (cov : Pf Γ (covers (targetSite α) x b x') 512) :
    Pf Γ (stepF g (α 11) a x') (2^241) := by
  have va := highValid h high ax
  have xa := highEdge h high vx ax
  have ba := highTag h high ar vr vb rb
  let P := Force.valid (targetSite α) a
  let Q := edge (targetSite α) a x'
  have hit := useCover (Order.extra P cov) (v:=a) (get List.mem_cons_self)
    (Order.extra P xa) (Order.extra P ba)
  have j := Force.addContext Γ Q
  have ans := atTop (q:=a) (r:=x') (h.map j) (high.map j) (get List.mem_cons_self)
  exact pad (ans.inlineProof (hit.inlineProof va)) (by decide)

end MixedHistory.Projected

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
