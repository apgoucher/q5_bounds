import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortCompare
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMixCover
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginJoint
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeetCut
/-! Joining steps from two stages of the same history. -/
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

open Atoms.Equation (makeSet openOne Unions)
open Order.Compose.Joint (Merge)

theorem accept {P : HF.Formula n} (a : Pf Γ P d) (sz : depth P ≤ 1000)
    (go : Force.extend id Γ (P :: Γ) → Pf (P :: Γ) P 0 → Pf (P :: Γ) .bot e) :
    Pf Γ .bot (max d e+3) :=
  cite a sz (of_decide_eq_true rfl) (go (Force.addContext Γ P) (get List.mem_cons_self))

theorem assumeStep (a : Pf Γ (stepF g b x y) d)
    (go : ∀ {Δ}, Force.extend id Γ Δ → Pf Δ (stepF g b x y) 0 → Pf Δ .bot e) :
    Pf Γ .bot (max d e+3) :=
  accept a ((dep_step ..).trans (by decide)) (fun i => go i)

theorem atHead (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (top : Stage Γ g θ V) (hit : Pf Γ (entry R q r) 512) :
    Pf Γ (stepF g θ q r) (2^228) := by
  have k := Common.lowRelation h.zone.env.ground.equality h.slice hit
  exact pad (atOrdinal h.law (pad (ordOfReg top.frame.reg) (by decide))
    (pad top.history (by decide)) (pad k (by decide))) (by decide)

theorem atTop (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (top : Stage Γ g (α 11) M) (hit : Pf Γ (edge (targetSite α) q r) 512) :
    Pf Γ (stepF g (α 11) q r) (2^228) := by
  have k := LowTag.Cut.readEdge (w:=targetSite α) h.zone.env.ground.equality h.zone.table hit
  exact pad (atOrdinal h.law (pad (ordOfReg top.frame.reg) (by decide))
    (pad top.history (by decide)) (pad k (by decide))) (by decide)

theorem toHead (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (bot : Stage Γ g θ V) (vq : Pf Γ (.mem q C) 12500)
    (hq : Pf Γ (stepF g θ r q) (2^160)) :
    Pf Γ (.mem r C) (2^200) ∧ Pf Γ (entry R r q) (2^200) := by
  have diag := Order.introduce (bot.history.andI (stepSelf hq) (Order.recordFits g θ r r))
  have val := ap (readCarrier (s:=θ) (B:=C) (pad h.slice.choice.carrier (by decide)) r).2 diag
  have rel := Order.introduce (bot.history.andI hq (Order.recordFits g θ r q))
  have low := ap (readCarrier (s:=θ) (B:=C) (pad h.slice.choice.carrier (by decide)) q).1 vq
  let P := Order.describes edgeF R θ
  have write := Order.Compose.Joint.Ordinals.writeAt (D:=R) (s:=θ)
    (d:=2^175) (get (u:=P) List.mem_cons_self) (.tail P h.zone.pair)
    (pad (Order.extra P rel) (by decide)) (pad (Order.extra P low) (by decide))
  exact ⟨pad val (by decide),pad (write.inlineProof h.slice.choice.edges) (by decide)⟩

private theorem combine (env : Order.Compose.Joint.Ordinals.Inputs Γ)
    (lo : Stage Γ g θ H) (hi : Stage Γ g b M)
    (lt : Pf Γ (.mem θ b) 0)
    (high : Pf Γ (stepF g b x x) 0) (low : Pf Γ (stepF g θ y c) 0)
    (cut : Pf Γ (cutF x θ c) 0)
    (pair : Pf Γ (doubleton x y p) 0) (un : Pf Γ (Atoms.Equation.join p z) 0) :
    Merge Γ g θ b x y c z := by
  have s := Order.Compose.Joint.Ordinals.unionSupport env hi.frame.reg lt high low pair un
  have l := Order.Compose.Joint.limits lo.frame
    (env.reverse (pad (ordOfReg lo.frame.reg) (by decide))) high low
  have rank := Order.Compose.mono env.ground (ordOfReg hi.frame.reg)
    (Decide.NameChild.existsLevel (unpack high).left.pf) lt (unpack low).left.pf
  exact ⟨env.ground,hi.history,high,low,⟨pad cut (by decide),small (dep_cut ..)⟩,l,
    s.left,s.right,s.split,s.rawZ,s.rankZ,pad rank (by decide)⟩

theorem joinSteps (env : Order.Compose.Joint.Ordinals.Inputs Γ)
    (pair : Order.pairLaw n ∈ Γ) (un : Unions Γ)
    (lo : Stage Γ g θ H) (hi : Stage Γ g b M)
    (lt : Pf Γ (.mem θ b) 0)
    (high : Pf Γ (stepF g b x x) 0) (low : Pf Γ (stepF g θ y c) 0)
    (cut : Pf Γ (cutF x θ c) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Pf Δ (stepF (f g) (f b) z (f x)) 0 →
        Pf Δ (stepF (f g) (f b) z (f y)) 0 →
        Pf Δ (Order.Compose.sub (f x) z) 256 → Pf Δ (Order.Compose.sub (f y) z) 256 →
        Pf Δ .bot d) :
    Pf Γ .bot (max d (2^200)+150) := by
  refine pad (openOne (q:=.bot) (e:=max d (2^200)+70) (makeSet pair x y)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Ξ i h
  refine pad (openOne (q:=.bot) (e:=max d (2^200)+12) ((un.map i).give 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Θ j v
  have k := comp i j
  have ck := carry k cut
  rw [renCut] at ck
  have mx := combine (z:=0) (p:=1) (env.map k) (lo.map k) (hi.map k) (carry k lt)
    (stepCarry k high) (stepCarry k low) ck (carry j h) v
  have left := mx.below mx.left (pad (unpack mx.high).left.pf (by decide))
  have right := mx.below mx.right mx.rankY
  refine pad (assumeStep (e:=max d (2^200)+3) left ?_) (by omega)
  intro _ l a
  refine pad (assumeStep (e:=d) (stepCarry l right) ?_) (by omega)
  intro _ u b
  have m := mx.map (comp l u)
  exact go (comp k (comp l u)) 0 (stepCarry u a) b m.left m.right

end MixedHistory.Projected

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
