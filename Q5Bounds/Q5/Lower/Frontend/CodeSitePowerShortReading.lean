import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortState
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortReach
/-! Reading both kinds of projected value at a common head. -/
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

open HeadForcing.Dependent.Transition (carryHistory refineHistory refinePrefix)
open HeadForcing.Dependent.Transition.Short (Rules sameMap carryLink)
open Greatest.Permutation (cite changeFirst)
open GraphKit.Orders (dep_in)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (ordinalDown)
attribute [local irreducible] checkAt Q5Bounds.Choice.SetForcing.Atomic.translate

namespace MixedHistory.Projected
variable {G E L K₀ F k J I Z V : Fin n}
variable {A : QuotientRows.Args n}

/-- The index and checked value of a reading, now at the common head r. -/
structure Reading (Γ : List (HF.Formula n)) (w : Site n)
    (i v s r j J x Y : Fin n) : Prop where
  below : Pf Γ (edge w r v) 512
  member : Pf Γ (.mem j i) 96
  index : Pf Γ (checkAt J j) 512
  value : Pf Γ (checkAt Y x) 512
  link : Pf Γ (Link w r s J Y) 512

theorem Reading.map (u : Reading Γ w i v s r j J x Y) (h : Force.extend f Γ Δ) :
    Reading Δ (w.map f) (f i) (f v) (f s) (f r) (f j) (f J) (f x) (f Y) :=
  ⟨carryEdge h u.below,carry h u.member,carryCheck h u.index,carryCheck h u.value,
    carryLink h u.link⟩

private theorem shiftCheck (E : Order.EqEnv Γ) (eq : Pf Γ (.eq x y) 0)
    (ck : Pf Γ (checkAt I x) 512) : Pf Γ (checkAt I y) 13000 := by
  let a : Fin 1 → Fin n := fun _ => I
  have b : Pf Γ (rename (Fin.cases x a) (checkAt 1 0)) 512 := by rw [renCheck]; exact ck
  have z := changeFirst E (checkAt (1:Fin 2) 0) ((Decide.checkDepth ..).trans (by decide))
    a eq b
  rw [renCheck] at z
  exact pad z (by decide)

private theorem withReading (O : Force.Preorder Γ A.head)
    (vr : Pf Γ (.mem r A.C) 512) (rq : Pf Γ (entry A.R r q) 512)
    (law : Hit Γ (Records.fields A i v s t j q k x J Y) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Reading Δ (A.head.map f) (f i) (f v) (f s) (f r) (f j) (f J) (f x) (f Y) →
      Pf Δ .bot d) (vv : Pf Γ (.mem v A.C) 512) :
    Pf Γ .bot (max d (2^240)+6) := by
  unfold Records.fields at law
  have head := law.right.right.right
  have vq : Pf Γ (Force.valid A.head q) 512 := pad head.left.pf (by decide)
  have rv := chainJoin O vv vq vr rq head.right.left.pf
  have vals := head.right.right.right
  have link := descendLink O vq vr rq vals.right.right.pf
  have size : depth (Link A.head r s J Y) ≤ 256 :=
    (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2) r
      A.head.carrier A.head.order (three s J Y)).trans (by decide +kernel)
  let P := edge A.head r v
  let Q := Link A.head r s J Y
  have h := comp (Force.addContext Γ P) (Force.addContext _ Q)
  have ans := go h ⟨get (.tail _ List.mem_cons_self),
    pad (carry h law.right.right.left.pf) (by decide),
    pad (carryCheck h vals.left.pf) (by decide),
    pad (carryCheck h vals.right.left.pf) (by decide),get List.mem_cons_self⟩
  have a := cite (Q:=.bot) (Order.extra P link)
    (size.trans (by decide)) (of_decide_eq_true rfl) ans
  exact pad (cite rv (of_decide_eq_true rfl) (of_decide_eq_true rfl) a) (by omega)

theorem State.readAt (h : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (vr : Pf Γ (.mem r C) 512) (rq : Pf Γ (entry R r q) 512)
    (hit : Pf Γ (entry E q x) e)
    (initial : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (.eq (f t) (f x)) 0 → Pf Δ (checkAt (f D) (f x)) 512 → Pf Δ .bot d)
    (past : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ j J Y, Reading Δ ⟨f C,f R,f (α 16)⟩ (f i) (f v) (f s) (f r) j J (f x) Y →
      Pf Δ .bot d) :
    Pf Γ .bot (max e (max d (2^240))+65000) := by
  refine pad (h.inspect (d:=max d (2^240)+12) hit ?_ ?_) (by omega)
  · intro m Δ f j _ tx
    let P := checkAt (f D) (f x)
    have ck := shiftCheck (h.query.zone.env.ground.equality.map j) tx
      (pad (carryCheck j h.query.start.point) (by decide))
    have ans := initial (comp j (Force.addContext Δ P)) (Order.extra P tx) (get List.mem_cons_self)
    exact pad (cite ck ((checkDepth ..).trans (by decide)) (of_decide_eq_true rfl) ans) (by omega)
  intro m Δ f j b k c J Y law
  refine pad (withReading (d:=d) (A:=(⟨C,R,θ,targetSite α,u,σ,y⟩ : QuotientRows.Args n).map f)
    (h.query.order.map j)
    (r:=f r) (q:=f q) (carry j vr) (carry j rq) law ?_ (carry j h.live)) (by omega)
  intro l Ξ g e' u'
  exact past (comp j e') (g b) (g J) (g Y) u'

theorem Reading.stepAt (u : Reading Γ w i v s r j J x Y) (R : Rules Γ w)
    (vv : Pf Γ (Force.valid w v) 512) (vr : Pf Γ (Force.valid w r) 512)
    (ca : Pf Γ (checkAt a i) 24) (ok : Pf Γ (GoodAt w v a s U B T D) (2^247)) :
    Pf Γ (StepAt w r J s Y U B T D) (2^247+2000) := by
  have act := Decide.Graph.realiseAt w r R.E R.pair R.zero R.uniq
    (pad ca (by decide)) (pad u.member (by decide)) u.index
  have good := refinePrefix R.O vv vr (pad u.below (by decide)) ok
  exact pad (step R.O vr good (pad (childMember R.A vr act) (by decide))
    (pad u.link (by decide))) (by decide)

theorem Reach.identical (a : Reach Γ A p x y d) (R : Rules Γ A.head)
    (vp : Pf Γ (.mem p A.C) 512) (eq : Pf Γ (.eq x y) e) :
    Pf Γ .bot (max e (max d (2^247+14000))+15) := by
  let P := HF.Formula.eq x y
  have j := Force.addContext Γ P
  have ans := Reach.equal (A:=A) (a.map j) (R.map j) (Order.extra P vp)
    (get List.mem_cons_self)
  exact pad (cite eq (of_decide_eq_true rfl) (of_decide_eq_true rfl) ans) (by omega)

end MixedHistory.Projected

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
