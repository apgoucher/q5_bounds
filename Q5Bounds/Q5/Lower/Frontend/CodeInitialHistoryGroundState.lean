import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortClosure
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixRegion
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecision

/-! # A mixed candidate over the two orders at a local failure

The comparison table is known only through its reading law. A recorded
pair consists of a genuine head condition and a value read there from
the checked history. Retain the point from which the descent starts as
a separate record, even when the preceding history is empty.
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

abbrev limit : Nat := 2^248 + 2^247

structure Input (Γ : List (HF.Formula n)) (w : Site n)
    (θ H δ₀ M t C R p D : Fin n) : Prop where
  zone : Region Γ w θ H δ₀ M
  base : SiteAt Γ C R θ
  rules : Rules Γ ⟨C,R,w.names⟩
  same : Pf Γ (Same.allChecks ⟨C,R,w.names⟩) (2^246+31)
  live : Pf Γ (Force.valid w t) 512
  low : Pf Γ (.mem p C) 512
  cut : LowTag.Cut Γ t θ H p
  point : Pf Γ (checkAt D t) 512

theorem Input.map (u : Input Γ w θ H δ₀ M t C R p D) (j : Force.extend f Γ Δ) :
    Input Δ (w.map f) (f θ) (f H) (f δ₀) (f M) (f t) (f C) (f R) (f p) (f D) :=
  ⟨u.zone.map j,u.base.map j,u.rules.map j,sameMap j u.same,carryValid j u.live,
   carry j u.low,u.cut.map j,carryCheck j u.point⟩

structure State (Γ : List (HF.Formula n)) (w : Site n)
    (θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z : Fin n) : Prop where
  query : Input Γ w θ H δ₀ M t C R p D
  read : Read Γ ⟨C,R,w.names⟩ w F₀ θ B
  length : Pf Γ (.mem i θ) 24
  checked : Pf Γ (checkAt a i) 24
  live : Pf Γ (.mem v C) 512
  start : Pf Γ (entry R v p) (2^239+18)
  history : Pf Γ (History ⟨C,R,w.names⟩ v a X s) (2^247)
  good : Pf Γ (GoodAt ⟨C,R,w.names⟩ v a s X B T D) (2^247)
  table : Records.Table Γ ⟨C,R,θ,w,θ,θ,θ⟩ i v s K₀ L G
  image : Image Γ (w) C G v t F E
  spec : Pf Γ (spec z M v C (w.carrier) θ E) 0
  cut : Pf Γ (cutF z θ v) 0

theorem State.map (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (j : Force.extend f Γ Δ) :
    State Δ (w.map f) (f θ) (f H) (f δ₀) (f M) (f t) (f C) (f R) (f p) (f X) (f D) (f F₀) (f B) (f T) (f i) (f a) (f s) (f v) (f K₀) (f L) (f G)
      (f F) (f E) (f z) := by
  have desc := carry j h.spec
  have cut := carry j h.cut
  rw [Prepared.Bearing.HeadSite.Five.Mixing.specMap] at desc
  rw [Order.Compose.renCut] at cut
  exact ⟨h.query.map j,Read.map h.read j,carry j h.length,
    carryCheck j h.checked,carry j h.live,carry j h.start,carryHistory j h.history,
    carryPrefix j h.good,h.table.map j,h.image.map j,desc,cut⟩

open Greatest.Permutation (cite changeTwo pairInj)
open private MixedHistory.Records.keySlots from Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortFunctional
open private Union.single from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead
open QuotientRows (payload)
attribute [local irreducible] checkAt Q5Bounds.Choice.SetForcing.Atomic.translate

theorem State.inspect (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (hit : Pf Γ (entry E q x) e)
    (initial : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (.eq (f v) (f q)) 0 → Pf Δ (.eq (f t) (f x)) 0 → Pf Δ .bot d)
    (past : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ j k r J Y, Hit Δ (Records.fields ((⟨C,R,θ,w,θ,θ,θ⟩ : QuotientRows.Args n).map f)
        (f i) (f v) (f s) r j (f q) k (f x) J Y) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max e d + 64000) := by
  have eq := h.query.zone.env.ground.equality
  refine pad (h.image.split (d:=d+40000) eq hit
    (fun j a b => pad (initial j a b) (by omega)) ?_) (by omega)
  intro m Δ f l j k key row
  refine pad ((h.table.map l).entryAt (e:=d+16000) (eq.map l) (k:=k) (x:=f x)
    (pad row (by decide)) ?_) (by omega)
  intro o Ξ g b r j' q' J Y law
  have orig : Pf Ξ (op (g j) (g (f q)) (g k)) 0 := carry b key
  have a := law
  unfold Records.fields at a
  have c := comp l b
  obtain ⟨ej,eq'⟩ := pairInj (eq.map c) a.left.pf orig
  have z' := MixedHistory.Records.keySlots (eq.map c) (pad ej (by decide)) (pad eq' (by decide)) law
  let P := Records.fields ((⟨C,R,θ,w,θ,θ,θ⟩ : QuotientRows.Args n).map (g ∘ f))
    (g (f i)) (g (f v)) (g (f s)) r (g j) (g (f q)) (g k) (g (f x)) J Y
  have w := Force.addContext Ξ P
  have ans := past (comp c w) (g j) (g k) r J Y ⟨get List.mem_cons_self,z'.size⟩
  exact pad (cite z'.pf (z'.size.trans (by decide)) (of_decide_eq_true rfl) ans) (by omega)

private theorem initialActive
    (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (same : Pf Γ (.eq v q) 0) (pair : Pf Γ (.eq t x) 0) :
    Pf Γ (payload .member ⟨C,R,θ,w,θ,θ,θ⟩ q x) (2^239+16000) := by
  let A : QuotientRows.Args n := ⟨C,R,θ,w,θ,θ,θ⟩
  let b : QuotientRows.Args 6 := ⟨2,3,4,⟨5,5,5⟩,5,5,5⟩
  let P : HF.Formula 6 := payload .member b 0 1
  let w : Fin 4 → Fin n := Fin.cases C (three R θ (w.carrier))
  have l := h.query
  have yes : Admits Γ A.head A.θ v t (2^239+18) :=
    ⟨p,pad l.cut.desc.pf (by decide),l.low,h.start⟩
  have act := QuotientRows.activePayload (A:=A) h.query.live yes
  have sz := QuotientRows.payloadSize .member b 0 1
  have input : Pf Γ (rename (Fin.cases v (Fin.cases t w)) P) (max (2^239+18) 512+84) := by
    unfold P
    rw [QuotientRows.payloadMap]
    exact act
  have out := changeTwo h.query.zone.env.ground.equality P (sz.trans (by decide))
    w same pair input
  unfold P at out
  rw [QuotientRows.payloadMap] at out
  exact pad out (by decide)

theorem State.admitsAt (h : State Γ w θ H δ₀ M t C R p X D F₀ B T i a s v K₀ L G F E z)
    (hit : Pf Γ (entry E q x) e)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Admits Δ ((⟨C,R,w.names⟩ : Site n).map f) (f θ) (f q) (f x) 512 → Pf Δ .bot d) :
    Pf Γ .bot (max e d + 2^240) := by
  let A : QuotientRows.Args n := ⟨C,R,θ,w,θ,θ,θ⟩
  let P := payload .member A q x
  have sz := QuotientRows.payloadSize .member A q x
  have body : Pf (P :: Γ) .bot (max 24 d + 48) := by
    have a : Hit (P :: Γ) P 0 := ⟨get List.mem_cons_self,sz⟩
    change Hit (P :: Γ) (QuotientRows.activeAt A q x) 0 at a
    unfold QuotientRows.activeAt QuotientRows.feeds at a
    refine Union.single (Q:=.bot) (d:=d) a.right (of_decide_eq_true rfl) ?_
    intro Δ k b _
    exact go (comp (Force.addContext Γ P) k)
      ⟨0,pad b.left.pf (by decide),pad b.right.left.pf (by decide),
        pad b.right.right.pf (by decide)⟩
  have yes : Pf Γ P (e+2^239+90000) := by
    let N := P.imp .bot
    have a := Force.addContext Γ N
    have z' : Pf (N :: Γ) .bot (e+2^239+85000) := by
      refine pad ((h.map a).inspect (d:=2^239+17000) (q:=q) (x:=x) (Order.extra N hit) ?_ ?_) (by omega)
      · intro m Δ f b vp tx
        have a' := initialActive (h.map (comp a b)) vp tx
        have no : Pf Δ ((payload .member (A.map f) (f q) (f x)).imp .bot) 0 := by
          have u' : Pf Δ (rename f N) 0 := get (b _ List.mem_cons_self)
          unfold N P at u'
          rw [rename,QuotientRows.payloadMap] at u'
          exact u'
        exact pad (ap no a') (by decide)
      intro m Δ f b j k r J Y law
      have no : Pf Δ ((payload .member (A.map f) (f q) (f x)).imp .bot) 0 := by
        have u' : Pf Δ (rename f N) 0 := get (b _ List.mem_cons_self)
        unfold N P at u'
        rw [rename,QuotientRows.payloadMap] at u'
        exact u'
      unfold Records.fields at law
      exact pad (ap no law.right.right.right.right.right.left.pf) (by decide)
    apply z'.impI.classical.enlarge _ (by omega)
    change depth P ≤ 430 at sz
    simp only [N,price,depth,K]
    omega
  exact pad (cite yes (sz.trans (by decide)) (of_decide_eq_true rfl) body) (by omega)

end GeneralMix

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
