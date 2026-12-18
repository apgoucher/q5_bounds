import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortFire
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortLevels
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMixAgreement
/-! Agreement of two active history rows at every later test. -/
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
open Prepared.Bearing.HeadSite.Five.Mixing (Active Stage TriggerInputs nextStepAt spec specMap)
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

open Prepared.Bearing.HeadSite.Five.Mixing (withCutAt)
open private Union.single from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead
variable {μ u' a' : Fin n}
attribute [local irreducible] stepF cutF regularF spec

private theorem denyLater (a : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (h : Levels Γ g θ τ (α 11) μ V M z b l r)
    (left : Active Γ g C (α 14) θ E τ b j c q x)
    (right : Active Γ g C (α 14) θ E τ b j c' q' x')
    (no : Pf Γ ((HF.Formula.eq c c').imp .bot) 96)
    (vr : Pf Γ (.mem s C) 512) (vh : Pf Γ (.mem u' C) 512)
    (sh : Pf Γ (entry R s u') 512)
    (cov : Pf Γ (covers (targetSite α) x u' x') 512)
    (ax : Pf Γ (stepF g (α 11) a' x) 0)
    (ab : Pf Γ (stepF g (α 11) a' b) 0)
    (as' : Pf Γ (stepF g (α 11) a' s) 0) :
    Pf Γ .bot (2^243+1) := by
  have ay := useHighTag a h.top ax as' vr vh sh left.image cov
  have eq := agreeRows (TriggerInputs.basis (MixedHistory.Projected.inputs a)) h.middle h.top h.late h.coord
    h.diag ab (pad ax (by decide)) ay left.firing right.firing
  exact pad (ap no eq) (by decide)

private theorem denySteps (a : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (h : Levels Γ g θ τ (α 11) μ V M z b l r)
    (left : Active Γ g C (α 14) θ E τ b j c q x)
    (right : Active Γ g C (α 14) θ E τ b j c' q' x')
    (no : Pf Γ ((HF.Formula.eq c c').imp .bot) 96)
    (vr : Pf Γ (.mem s C) 512) (sr : Pf Γ (entry R s r) 512)
    (vh : Pf Γ (.mem u' C) 512) (sh : Pf Γ (entry R s u') 512)
    (cov : Pf Γ (covers (targetSite α) x u' x') 512)
    (sx : Pf Γ (cutF x τ Z) 0) (low : Pf Γ (stepF g τ b Z) (2^233)) :
    Pf Γ .bot (2^243+1000) := by
  have self := ap ((Union.preorderAt a.scope).refl x) left.image
  let P := edge (targetSite α) x x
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
    (TriggerInputs.basis (MixedHistory.Projected.inputs a₀)) v'.low v'.middle v'.top v'.early v'.late
    v'.diag (stepCarry u sr') v'.first (stepCarry (comp j u) xx') low' c₀ ?_) (by decide)
  intro m Λ f m' z' zx zb zs
  have all := comp e m'
  exact denyLater (s:=f s) (u':=f u') (a':=z') (a.map all) (h.map all)
    (left.map all) (right.map all) (carry all no) (carry all vr) (carry all vh)
    (carry all sh) (carry all cov) zx zb zs

private theorem noTag (s₀ : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (h : Levels Γ g θ τ (α 11) μ V M z b l r)
    (left : Active Γ g C (α 14) θ E τ b j c q x)
    (right : Active Γ g C (α 14) θ E τ b j c' q' x')
    (no : Pf Γ ((HF.Formula.eq c c').imp .bot) 96) :
    Reach Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ r x x' (2^244) := by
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
    (TriggerInputs.basis (MixedHistory.Projected.inputs w.query))
    w.query.slice.choice.carrier w.query.slice.limit w.query.zone.table.carrier w.query.law
    (fun hit => atHead w.query levels.low hit) w.spec a' (Admits.map adm l') cut
  exact denySteps (s:=g'' (g' t')) (u':=g'' (g' u')) w.query levels a' (right.map all)
    (carry all no) (carry j vt) (carry j tr) (carry j vu) (carry j tu)
    (carry j cov) cut bx

private theorem dispute (s₀ : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (h : Levels Γ g θ τ (α 11) μ V M z b l r)
    (left : Active Γ g C (α 14) θ E τ b j c q x)
    (right : Active Γ g C (α 14) θ E τ b j c' q' x')
    (no : Pf Γ ((HF.Formula.eq c c').imp .bot) 0) :
    Pf Γ .bot (limit+180000) := by
  have a₀ := s₀.query
  let P := HF.Formula.eq c' c
  have flip : Pf Γ (P.imp .bot) 96 := by
    have eq : Pf (P :: Γ) P 0 := get List.mem_cons_self
    have yes := (a₀.zone.env.ground.equality.push P).symm eq
    exact (ap (Order.extra P no) yes).impI.enlarge (of_decide_eq_true rfl) (by decide)
  obtain ⟨vr,rq⟩ := toHead a₀ h.low left.selector (pad (h.project a₀.slice.choice.carrier left) (by decide))
  have rr := (toHead a₀ h.low right.selector (pad (h.project a₀.slice.choice.carrier right) (by decide))).2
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

private theorem withTest (s₀ : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (lo : Stage Γ g θ μ) (mid : Stage Γ g τ V) (high : Stage Γ g (α 11) M)
    (st : Pf Γ (.mem θ τ) 0) (lt : Pf Γ (.mem τ (α 11)) 0)
    (co : Pf Γ (coordinateF τ) 0) (sl : Pf Γ (cutF b θ r) 0)
    (test : Pf Γ (Order.Compose.test g z τ b) 0)
    (left : Active Γ g C (α 14) θ E τ b j c q x)
    (right : Active Γ g C (α 14) θ E τ b j c' q' x')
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
  have L : Levels _ g.succ θ.succ τ.succ (α 11).succ μ.succ V.succ M.succ
      z.succ b.succ 0 r.succ := ⟨lo.map all,mid.map all,high.map all,st',lt',co',
        sl',cz,test'',diag'⟩
  exact dispute (s₀.map all) L (left.map all) (right.map all) (carry all no)

private theorem atMiddle (s₀ : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (mid : Stage Γ g τ V) (high : Stage Γ g (α 11) M)
    (lt : Pf Γ (.mem τ (α 11)) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g z τ b) 0)
    (left : Active Γ g C (α 14) θ E τ b j c q x)
    (right : Active Γ g C (α 14) θ E τ b j c' q' x')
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

theorem agreementAt : AgreementAt Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z h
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

end MixedHistory.Projected

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
