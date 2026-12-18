import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMixAgreement
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSecondLate

/-! # Old and new firings in a history selector

An early firing is already represented in the old cut. A late firing
opens an actual row of the projected table, so two such observations
fall under the local agreement hypothesis. -/
set_option pp.maxSteps 1000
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
open Prepared.Bearing.HeadSite.Five.Mixing (Stage Active spec headSub openFiring)
open Prepared.Bearing.HeadSite.Five.HistoryTable (atOrdinal)
open GraphKit.Orders (carrierF edgeF cutF relationF stepF regularF)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
namespace MixedHistory.Projected
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
  {b g z h i σ C R κ N X D B T Y G E L K₀ F o : Fin n}

open GraphKit.Orders (dep_con coordinateF dep_cut inLevelF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
open private Prepared.Bearing.HeadSite.Five.Mixing.lateRow from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSecondLate
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open Order.Compose (stepCarry regularAt unpack evalAt renCoord depthRaw)
variable {τ j' x' V : Fin n} {Q : HF.Formula n}

variable {δ : Fin n} {cap : Nat}

/-- The new row only needs its cut, the two level bounds, and agreement
of observations after every extension. Both history arguments supply
these laws, at different proof heights. -/
structure Meeting (Γ : List (HF.Formula n)) (θ H δ M C W v E z : Fin n) (cap : Nat) : Prop where
  lo : CheckRank.Frame Γ θ H
  env : Order.Compose.Joint.Ordinals.Inputs Γ
  lt : Pf Γ (.mem θ δ) 24
  carrier : Pf Γ (Order.describes carrierF C θ) 24
  law : Order.closed n Order.Change.law ∈ Γ
  live : Pf Γ (.mem v C) 512
  description : Pf Γ (spec z M v C W θ E) 0
  cut : Pf Γ (cutF z θ v) 0
  agree : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ g τ b, Stage Δ g (f δ) (f M) → Pf Δ (.mem τ (f δ)) 0 → Pf Δ (coordinateF τ) 0 →
      Pf Δ (Order.Compose.test g (f z) τ b) 0 →
      ∀ j c c' q x q' x', Active Δ g (f C) (f W) (f θ) (f E) τ b j c q x →
        Active Δ g (f C) (f W) (f θ) (f E) τ b j c' q' x' → Pf Δ (.eq c c') (cap+2^242)

theorem Meeting.map (h : Meeting Γ θ H δ M C W v E z cap) (i : Force.extend f Γ Δ) :
    Meeting Δ (f θ) (f H) (f δ) (f M) (f C) (f W) (f v) (f E) (f z) cap := by
  have d := carry i h.description
  have c := carry i h.cut
  have a := carry i h.carrier
  rw [Prepared.Bearing.HeadSite.Five.Mixing.specMap] at d
  rw [Order.Compose.renCut] at c
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at a
  exact ⟨h.lo.map i,h.env.map i,carry i h.lt,a,Greatest.Permutation.Mixed.carryLaw i h.law,
    carry i h.live,d,c,fun j => h.agree (comp i j)⟩

private theorem cutBounds (h : Meeting Γ θ H δ M C W v E z cap)
    (rawz : Pf Γ (Order.Compose.raw z) 0) (old : Pf Γ (stepF g θ v v) 0) :
    Order.Compose.Joint.Bounds Γ z v θ := by
  have k := h.lo
  have hq : Hit Γ (Order.Compose.raw z) 72 := ⟨pad rawz (by decide),small (depthRaw _)⟩
  constructor
  · intro m Δ f j w t i x b lt mem row
    exact pad (Order.Compose.Joint.earlyRow (k.map j) (hq.shiftRaw j)
      lt (j:=i) (y:=x) (b:=b) ⟨row,of_decide_eq_true rfl⟩ mem) (by decide)
  · intro m Δ f j w t i x b coord mem row
    have l := k.map j
    exact h.env.reverse (pad (ordOfReg k.reg) (by decide)) j t (ordOfReg (regularAt coord))
      (Order.Compose.Joint.rowStage l.ground (ordOfReg l.reg) (unpack (stepCarry j old)).left.pf mem row)

private theorem early (h : Meeting Γ θ H δ M C W v E z cap)
    (bot : Stage Γ g θ V) (bounds : Order.Compose.Joint.Bounds Γ z v θ)
    (old : Pf Γ (stepF g θ v v) 0)
    (low : Pf Γ (.mem τ θ) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g z τ b) 0)
    (l : Pf Γ (fires g z τ b j x) 0) (r : Pf Γ (fires g z τ b j x') 0) :
    Pf Γ (.eq x x') (2^161) := by
  have hit := Order.Compose.Joint.trigger bot.ground bot.history (unpack old).left.pf low co
    (unpack old).right.right.left (headSub h.cut) test
  have c := evalAt old low co hit
  have move : Order.Compose.Joint.Sends Γ g τ b z v Order.Compose.Joint.H := bounds.back (g:=g) (r:=b) (c:=v)
    ⟨pad h.cut (by decide),small (dep_cut ..)⟩ low (pad c (by decide))
  have k := ((Hit.mk c (small (dep_con ..))).atSlot j).atSlot x
  exact pad (((k.left.ap (move.applyAt l)).atSlot x').ap (move.applyAt r)).pf (by decide)

private theorem activeAt (h : Meeting Γ θ H δ M C W v E z cap)
    (top : Stage Γ g δ M) (bounds : Order.Compose.Joint.Bounds Γ z v θ)
    (lt : Pf Γ (.mem τ δ) 0) (co : Pf Γ (coordinateF τ) 0)
    (late : Pf Γ (Force.N (.mem τ θ)) 0)
    (hit : Pf Γ (fires g z τ b j x) 0) (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ → ∀ q y,
      Active Δ (f g) (f C) (f W) (f θ) (f E) (f τ) (f b) (f j) (f x) q y →
      Pf Δ (rename f Q) d) : Pf Γ Q (d+2^155+400+144) := by
  refine openFiring hit sz ?_
  intro m Δ f i w b' hw row r
  have c := carry i co
  rw [renCoord] at c
  have sm : depth (rename f Q) ≤ 430 := by rw [depth_rename]; exact sz
  refine Prepared.Bearing.HeadSite.Five.Mixing.lateRow (top.map i).ground.equality (h.map i).description (bounds.map i)
    c (carry i late) hw row sm ?_
  intro m' Δ' f' i' p y a' k
  rw [Line.rename_comp]
  have l := comp i i'
  exact use l p y (k.active (top.map l) (carry l lt) (carry i' r))

private theorem late (h : Meeting Γ θ H δ M C W v E z cap)
    (top : Stage Γ g δ M) (bounds : Order.Compose.Joint.Bounds Γ z v θ)
    (lt : Pf Γ (.mem τ δ) 0) (co : Pf Γ (coordinateF τ) 0)
    (later : Pf Γ (Force.N (.mem τ θ)) 0)
    (test : Pf Γ (Order.Compose.test g z τ b) 0)
    (l : Pf Γ (fires g z τ b j x) 0) (r : Pf Γ (fires g z τ b j x') 0) :
    Pf Γ (.eq x x') (cap+2^242+2^160) := by
  refine pad (activeAt (d:=cap+2^242+2^155+400+144) h top bounds lt co later l
    (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f i q y a
  rw [rename]
  have c := carry i co
  rw [renCoord] at c
  refine activeAt (d:=cap+2^242) (h.map i) (top.map i) (bounds.map i) (carry i lt) c
    (carry i later) (j:=f j) (b:=f b) (x:=f x') (carry i r) (of_decide_eq_true rfl) ?_
  intro m' Δ' f' i' q' y' a'
  have e := comp i i'
  have c := carry e co
  have ht := carry e test
  rw [renCoord] at c
  rw [Order.Compose.renTest] at ht
  exact h.agree e _ _ _ (top.map e) (carry e lt) c ht _ _ _ _ _ _ _ (a.map i') a'

theorem meet (h : Meeting Γ θ H δ M C W v E z cap)
    (top : Stage Γ g δ M) (bot : Stage Γ g θ V)
    (rawz : Pf Γ (Order.Compose.raw z) 0) (old : Pf Γ (stepF g θ v v) 0)
    (lt : Pf Γ (.mem τ δ) 0) (co : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g z τ b) 0)
    (l : Pf Γ (fires g z τ b j x) 0) (r : Pf Γ (fires g z τ b j x') 0) :
    Pf Γ (.eq x x') (cap+2^242+2^161) := by
  let P := HF.Formula.mem τ θ
  let N := Force.N P
  have bd := cutBounds h rawz old
  have i := Force.addContext Γ P
  have j' := Force.addContext Γ N
  have low := early (h.map i) (bot.map i) (bd.map i) (Order.extra P old)
    (get List.mem_cons_self) (Order.extra P co) (Order.extra P test) (Order.extra P l) (Order.extra P r)
  have high := late (h.map j') (top.map j') (bd.map j') (Order.extra N lt) (Order.extra N co)
    (get List.mem_cons_self) (Order.extra N test) (Order.extra N l) (Order.extra N r)
  exact pad (Order.Compose.Joint.byStage (Γ:=Γ) (t:=τ) (a:=θ) (P:=.eq x x')
    (of_decide_eq_true rfl) low high) (by omega)

open Order.Compose (renRaw renIn)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier)

private theorem atTest (h : Meeting Γ θ H δ M C W v E z cap)
    (top : Stage Γ g δ M) (bot : Stage Γ g θ V)
    (rawz : Pf Γ (Order.Compose.raw z) 0) (old : Pf Γ (stepF g θ v v) 0)
    (lt : Pf Γ (.mem τ δ) 0) (coord : Pf Γ (coordinateF τ) 0)
    (test : Pf Γ (Order.Compose.test g z τ b) 0) :
    Pf Γ (consistentF g z z τ b) (cap+2^242+2^162) := by
  let P := fires g.succ.succ z.succ.succ τ.succ.succ b.succ.succ 1 0
  let R := fires g.succ.succ.succ z.succ.succ.succ τ.succ.succ.succ b.succ.succ.succ 2 0
  let Θ := (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  let w := comp (Order.Compose.up Γ) (Order.Compose.up _)
  let k := comp (comp w (Force.addContext Θ P)) (Order.added R (P :: Θ))
  have c := carry k coord
  have a := carry k test
  have u := carry k rawz
  rw [renCoord] at c
  rw [Order.Compose.renTest] at a
  rw [renRaw] at u
  have p : Pf (P :: Θ) P 0 := get List.mem_cons_self
  have r := meet (j:=2) (x:=1) (x':=0) (τ:=τ.succ.succ.succ) (b:=b.succ.succ.succ) (h.map k) (top.map k) (bot.map k)
    u (stepCarry k old) (carry k lt) c a (carry (Order.added R (P :: Θ)) p) (get List.mem_cons_self)
  exact pad (((done r).imp.all.imp.leftRight (done p).imp).all.all
    (small (dep_con g z z τ b))) (by omega)

private theorem aboveCut (h : Meeting Γ θ H δ M C W v E z cap)
    (top : Stage Γ g δ M) (bot : Stage Γ g θ V)
    (rawz : Pf Γ (Order.Compose.raw z) 0) (rank : Pf Γ (inLevelF z δ) 0)
    (old : Pf Γ (stepF g θ v v) 0) :
    Pf Γ (stepF g δ z z) (cap+2^242+2^162+86) := by
  refine Order.Compose.build (pad rank (Nat.zero_le _)) (pad rank (Nat.zero_le _))
    (pad rawz (Nat.zero_le _)) ?_
  intro m Δ f j τ b lt coord test
  have w := carry j rawz
  rw [renRaw] at w
  exact atTest (h.map j) (top.map j) (bot.map j) w (stepCarry j old) lt coord test

theorem Meeting.step (h : Meeting Γ θ H δ M C W v E z cap)
    (top : Stage Γ g δ M) (rawz : Pf Γ (Order.Compose.raw z) 0) (rank : Pf Γ (inLevelF z δ) 0) :
    Pf Γ (stepF g δ z z) (cap+2^242+2^163) := by
  refine pad (top.lower (d:=cap+2^242+2^162+120) (η:=θ)
    (pad h.lo.reg (by decide)) (pad h.lt (by decide))
    ((GraphKit.Orders.dep_step ..).trans (by decide)) ?_) (by omega)
  intro m Δ f j V bot _
  rw [Order.renameStep]
  have a := h.map j
  have r := ap (readCarrier (B:=f C) (s:=f θ) (pad a.carrier (by decide)) (f v)).1 a.live
  have old := atOrdinal a.law (pad (ordOfReg bot.frame.reg) (by decide))
    (pad bot.history (by decide)) (pad r (by decide))
  let P := stepF (f g) (f θ) (f v) (f v)
  have i := Force.addContext Δ P
  have x := carry j rawz
  have y := carry j rank
  rw [renRaw] at x
  rw [renIn] at y
  have w := aboveCut (a.map i) ((top.map j).map i) (bot.map i)
    (Order.extra P x) (Order.extra P y) (get List.mem_cons_self)
  exact pad (Greatest.Permutation.cite old ((GraphKit.Orders.dep_step ..).trans (by decide))
    ((GraphKit.Orders.dep_step ..).trans (by decide)) w) (by omega)

theorem stepFromAgreement (agree : AgreementAt Ω) (h : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (top : Stage Γ g (α 11) M) (rawz : Pf Γ (Order.Compose.raw z) 0) (rank : Pf Γ (inLevelF z (α 11)) 0) :
    Pf Γ (stepF g (α 11) z z) (limit+2^242+2^163) := by
  have data : Meeting Γ θ H (α 11) M C (α 14) v E z limit :=
    ⟨h.query.zone.lo,h.query.zone.env,h.query.zone.lt,h.query.slice.choice.carrier,h.query.law,
      h.live,h.spec,h.cut,fun i => agree (h.map i)⟩
  exact data.step top rawz rank

end MixedHistory.Projected
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
