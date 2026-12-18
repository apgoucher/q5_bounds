import Q5Bounds.Q5.Lower.Frontend.CodeSetFacts
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerFullAtom
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonAgreement
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonAdvance
import Q5Bounds.Q5.Lower.Frontend.ForcingCrossStep
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortBase
import Q5Bounds.Q5.Lower.Frontend.ForcingJointGuardedRow

/-! Read a head edge on the high order by changing its history. -/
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
open Q5Bounds.Frontend.SetProof.Order (extra)
variable {C R κ N X D B T : Fin n}

open GraphKit.Orders (stepF regularF dep_cut dep_step dep_con dep_fire coordinateF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (hasF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Greatest.Permutation.Mixed (carryLaw)
open Prepared.Bearing.HeadSite.Five.HistoryTable (atOrdinal)
variable {k : Fin n}
open GraphKit.Orders (inLevelF dep_in dep_relation dep_edge)
open Q5Bounds.Choice.SetForcing.Term (rowF consistentF)

open private LowTag.Cut.identity from Q5Bounds.Q5.Lower.Frontend.CodeJointLowRows
open private Common.diagonal from Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonLift
open private Order.spec from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderRead
open Order.Compose.Joint (crossBounds stepUp highLevel)
variable {τ τ' ξ i' j₁ j₂ k₁ k₂ : Fin n} {Q P : HF.Formula n}

open private LowTag.Cut.decode from Q5Bounds.Q5.Lower.Frontend.CodeJointLowCompare

private theorem lowRelation (e : EqEnv Γ) (S : Slice Γ θ β σ C R κ)
    (h : Pf Γ (entry R q s) 512) :
    Pf Γ (relationF θ q s) 5318 := by
  let P := andF (VonNeumannArithmetic.ordered q.succ s.succ 0) (.mem 0 R.succ)
  let Q := Order.body θ.succ 0
  have hit : Hit Γ (ex P) 512 := ⟨h,of_decide_eq_true rfl⟩
  have t := (Order.spec (P:=edgeF) (C:=R.succ) (s:=θ.succ)
    (pad (S.map (added P Γ)).choice.edges (by decide)) 0 dep_edge).1
  rw [renameEdge] at t
  have r : Hit (P :: Γ.map (rename Fin.succ)) (ex (ex Q)) 155 :=
    ⟨ap t hit.opened.right.pf,(bodyDepth ..).trans (by decide)⟩
  have f := comp (added (ex Q) (P :: Γ.map (rename Fin.succ))) (added Q _)
  have ord := carry f hit.opened.left.pf
  rw [renameOrdered] at ord
  have l := r.opened.opened
  have u := LowTag.Cut.decode ((e.next P).map f) (b:=θ.succ.succ.succ)
    ord l.left.pf l.right.left.pf
  refine hit.elim (e:=5270) ?_ (small (dep_relation ..))
  rw [renameRelation]
  refine r.elim (e:=5222) ?_
  rw [renameRelation]
  refine r.opened.elim (e:=5174) ?_
  rw [renameRelation]
  exact done u

theorem headSmall (lo : CheckRank.Frame Γ θ H)
    (carrier : Pf Γ (Order.describes carrierF C θ) 24)
    (va : Pf Γ (.mem a C) 512) : Pf Γ (.mem a H) (2^102) := by
  have r := ap (readCarrier (s:=θ) (B:=C) (pad carrier (by decide)) a).1 va
  have h := Hit.mk (show Pf Γ (ex (Order.witness θ a a)) 513 from r)
    (small (dep_relation ..))
  have j := Union.opening h
  have k := lo.map j
  have l := memOfIn (k.ground.uniformAt (ordOfReg k.reg)) k.lev
    (unpack h.opened.right.pf).left.pf
  refine pad (h.elim (p:=.mem a H) (e:=2^101) (done (pad l (by decide)))
    (of_decide_eq_true rfl)) (by decide)

private theorem raiseStep (lo : CheckRank.Frame Γ θ H) (hi : CheckRank.Frame Γ b M)
    (env : Order.Compose.Joint.Ordinals.Inputs Γ) (lt : Pf Γ (.mem θ b) 0)
    (hist : Pf Γ (history g b) 0) (diag : Pf Γ (stepF g b t t) 0)
    (early : Pf Γ (stepF g θ a a) 0) (old : Pf Γ (stepF g θ v v) 0)
    (link : Pf Γ (stepF g θ a v) 0) (cut : Pf Γ (cutF a θ a) 0) :
    Pf Γ (relationF b a v) (2^202) := by
  have rev : Order.Compose.Joint.Reverse Γ θ := env.reverse (pad (ordOfReg lo.reg) (by decide))
  have lim := crossBounds env.ground rev lo.reg diag early
  have top := lim.liftStep early (highLevel env.ground hi.reg lt diag early)
  let P := stepF g b a a
  have j := Force.addContext Γ P
  have k := stepUp (env.map j).ground ((env.map j).reverse
    (pad (ordOfReg (lo.map j).reg) (by decide)))
    (Order.extra P lo.reg) (Order.extra P hi.reg) (Order.extra P lt) (Order.extra P hist)
    (x:=a) (get List.mem_cons_self) (Order.extra P old)
    ⟨pad (Order.extra P cut) (by decide),small (dep_cut ..)⟩ (Order.extra P link)
  have z := Order.Compose.Joint.Ordinals.asRelation (pad (Order.extra P hist) (by decide))
    (pad k (by decide))
  exact pad (z.inlineProof top) (by decide)

private theorem lowStep (lo : CheckRank.Frame Γ θ H) (hi : CheckRank.Frame Γ b M)
    (law : Order.closed n Order.Change.law ∈ Γ)
    (lt : Pf Γ (.mem θ b) 0) (hist : Pf Γ (history g b) 24)
    (link : Pf Γ (relationF θ a v) 5318) : Pf Γ (stepF g θ a v) (2^226) := by
  let P := history g θ
  have l := Prepared.Bearing.HeadSite.PinBuild.historyCut (pad hi.reg (by decide)) lt hist
  have j := Force.addContext Γ P
  have hh : Pf (P :: Γ) P 512 := get List.mem_cons_self
  have p := atOrdinal (carryLaw j law)
    (pad (ordOfReg (Order.extra P lo.reg)) (by decide)) (g:=g) hh
    (pad (Order.extra P link) (by decide))
  exact pad (p.inlineProof l) (by decide)

/-- Raise a head relation using just the two rank frames and the order laws. -/
theorem raiseAt (lo : CheckRank.Frame Γ θ H) (hi : CheckRank.Frame Γ b M)
    (env : Order.Compose.Joint.Ordinals.Inputs Γ) (lt : Pf Γ (.mem θ b) 24)
    (law : Order.closed n Order.Change.law ∈ Γ)
    (state : Hit Γ (Order.record g b t t) 0) (diag : Pf Γ (relationF θ a a) 5318)
    (old : Pf Γ (relationF θ v v) 5318) (link : Pf Γ (relationF θ a v) 5318)
    (cut : Pf Γ (cutF a θ a) (2^104)) : Pf Γ (relationF b a v) (2^229) := by
  exact pad (with_facts j keep [asc := lt] =>
    let m (x y : Fin n) (u : Pf Γ (relationF θ x y) 5318) :=
      lowStep (lo.map j) (hi.map j) (carryLaw j law) (get asc) (keep state.left.pf) (keep u)
    with_facts k carry [av := m a v link, aa := m a a diag, vv := m v v old,
        hist := keep state.left.pf, top := keep state.right.pf, below := keep cut] =>
      let ext := comp j k
      raiseStep (a:=a) (v:=v) (g:=g) (t:=t) (lo.map ext) (hi.map ext) (env.map ext)
        (carry (get asc)) (get hist) (get top) (get aa) (get vv) (get av) (get below))
    (by decide)

theorem Query.raiseRelation (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (va : Pf Γ (.mem a C) 512) (vv : Pf Γ (.mem v C) 512)
    (link : Pf Γ (entry R a v) 512) : Pf Γ (relationF (α 11) a v) (2^229+48) := by
  have st := Common.diagonal h.zone h.live
  have l := Union.opening st
  have k := h.map l
  have q := k.slice.choice
  have desc (x : Fin n) (e : Pf Γ (.mem x C) 512) :=
    pad (ap (readCarrier (s:=θ.succ) (B:=C.succ) (pad q.carrier (by decide)) x.succ).1
      (carry l e)) (show 513 ≤ 5318 by decide)
  have lo := headSmall k.zone.lo k.slice.choice.carrier (carry l va)
  let P := HF.Formula.mem a.succ H.succ
  have cut := LowTag.Cut.identity (s:=a.succ) (k.start.cut.map (Force.addContext _ P))
    (get List.mem_cons_self)
  refine st.elim (e:=2^229) ?_ (small (dep_relation ..))
  rw [renameRelation]
  exact done (raiseAt (g:=0) (t:=t.succ) k.zone.lo k.zone.hi k.zone.env k.zone.lt
    k.law st.opened
    (desc a va) (desc v vv) (lowRelation k.zone.env.ground.equality k.slice (carry l link))
    (pad (cut.inlineProof lo) (by decide)))

open private Common.validLow from Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonStart
open private Order.Compose.Joint.GuardRow.put from Q5Bounds.Q5.Lower.Frontend.ForcingJointGuardedRow
open Order.Compose.Joint.GuardRow (cutHere)
open HeadForcing.Dependent.Transition.Short (Earlier)
attribute [local irreducible] ready covers

theorem Query.liftHead (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (va : Pf Γ (.mem a C) 512) (vv : Pf Γ (.mem v C) 512)
    (link : Pf Γ (entry R a v) 512) :
    Pf Γ (Force.valid (targetSite α) a) (2^239) ∧
    Pf Γ (edge (targetSite α) a v) (2^239) := by
  have diag (x : Fin n) (l : Pf Γ (.mem x C) 512) :
      Pf Γ (relationF (α 11) x x) (2^238+2^230) := by
    let P := entry R x x
    have j := Force.addContext Γ P
    have e := (h.map j).raiseRelation (Order.extra P l) (Order.extra P l) (get List.mem_cons_self)
    exact pad (e.inlineProof (ap (h.order.refl x) l)) (by decide)
  have ans := h.raiseRelation va vv link
  have bound : depth carrierF ≤ 420 := (dep_relation 1 0 0).trans (by decide)
  have k := (Order.spec h.zone.table.carrier a bound).2
  rw [Order.renameCarrier] at k
  exact ⟨pad (ap k (diag a va)) (by decide),
    pad (h.zone.table.write h.zone.pair (pad ans (by decide)) (diag v vv)) (by decide)⟩

theorem Query.headInput (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (vv : Pf Γ (.mem v C) 512)
    (smallA : Pf Γ (.mem a H) 48) (va : Pf Γ (Force.valid (targetSite α) a) 512)
    (smallV : Pf Γ (.mem v H) (2^102)) (lv : Pf Γ (Force.valid (targetSite α) v) 512)
    (av : Pf Γ (edge (targetSite α) a v) (2^241+1)) :
    Pf Γ (.mem a C) (2^103) ∧ Pf Γ (entry R a v) (2^242) := by
  have ca := LowTag.Cut.identity h.start.cut (pad smallA (by decide))
  let V := HF.Formula.mem v H
  have cv := (LowTag.Cut.identity (s:=v) (h.start.cut.map (Force.addContext _ V))
    (get List.mem_cons_self)).inlineProof smallV
  let A := cutF a θ a
  let B := cutF v θ v
  let L := edge (targetSite α) a v
  have i := Force.addContext Γ A
  have c : LowTag.Cut (A :: Γ) a θ H a :=
    ⟨(h.map i).zone.lo,⟨get List.mem_cons_self,small (dep_cut ..)⟩,(h.map i).start.cut.incl⟩
  have ma := Common.validLow (h.map i).zone (h.map i).slice (carryValid i va) c
  have j := comp i (comp (Force.addContext _ B) (Force.addContext _ L))
  have k := h.map j
  have e := k.zone.projectEdge (v:=v) (y:=v) (q:=a) (x:=a) k.slice (carryValid j lv)
    (carry j vv) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have z := cutHere (Order.extra B (Order.extra A av)) (of_decide_eq_true rfl) (of_decide_eq_true rfl) e
  exact ⟨pad (ma.inlineProof ca) (by decide),
    pad ((z.inlineProof (Order.extra A cv)).inlineProof ca) (by decide)⟩

theorem Query.indexed (h : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (vv : Pf Γ (.mem v C) 512) (lv : Pf Γ (Force.valid (targetSite α) v) 512)
    (past : DensePast Γ ⟨C,R,α 16⟩ (targetSite α) u σ y σ q v) :
    Indexed Γ (targetSite α) u H σ y q v := by
  intro m d Δ f e x j js mx vx xv go
  have he := h.map e
  have mv := headSmall he.zone.lo he.slice.choice.carrier (carry e vv)
  obtain ⟨xc,b⟩ := he.headInput (carry e vv) mx vx mv (carryValid e lv) xv
  let A := HF.Formula.mem x (f C)
  let L := entry (f R) x (f v)
  have ext := comp (Force.addContext Δ A) (Force.addContext _ L)
  let d' := d+2^240
  have out : Pf (L :: A :: Δ) .bot (max d' moveBudget + 2^243) := by
    refine past (comp e ext) x j (carry ext js)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) ?_
    intro k Ξ g j' a s ma ax vs rd cov
    have e' := comp ext j'
    have hj := h.map (comp e e')
    have m' : Pf Ξ (.mem (g x) (g (f C))) 512 :=
      carry j' (get (.tail _ List.mem_cons_self))
    have smallA := headSmall hj.zone.lo hj.slice.choice.carrier ma
    obtain ⟨validA,edgeA⟩ := hj.liftHead ma m' ax
    let P := HF.Formula.mem a (g (f H))
    let V := Force.valid (targetSite (g ∘ f ∘ α)) a
    let E := edge (targetSite (g ∘ f ∘ α)) a (g x)
    have z : Force.extend id Ξ (E :: V :: P :: Ξ) := Atoms.EqLogic.keep fun _ h =>
      .tail _ (.tail _ (.tail _ h))
    have r := go (comp e' z) a s (get (.tail _ (.tail _ List.mem_cons_self)))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) (carryValid z vs)
      (Order.extra E (Order.extra V (Order.extra P rd))) (Order.extra E (Order.extra V (Order.extra P cov)))
    have r₁ := cutHere (Order.extra V (Order.extra P edgeA)) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) r
    have r₂ := cutHere (Order.extra P validA) (of_decide_eq_true rfl) (of_decide_eq_true rfl) r₁
    exact pad (r₂.inlineProof smallA) (by unfold d'; omega)
  have a := cutHere (Order.extra A b) (of_decide_eq_true rfl) (of_decide_eq_true rfl) out
  exact pad (a.inlineProof xc) (by unfold d' moveBudget; omega)
open Prepared.Bearing.HeadSite.Five.Mixing (supportLayer supportLimit typedSize packageType)
open Greatest.Permutation (Row openRow)
namespace Insert
variable {τ τ' ξ i' j₁ j₂ k₁ k₂ : Fin n} {Q P : HF.Formula n}
open Order.Compose.Joint (cover push shrinkCons)
open Order.Compose.Joint.Ordinals (Inputs coverAt)

structure Fresh (Γ : List (HF.Formula n)) (p s q z σ i y a : Fin n) : Prop where
  laws : Order.Compose.Joint.Ordinals.Inputs Γ
  one : Pf Γ (doubleton z z s) 0
  row : Pf Γ (rowF z σ i y a) 0
  split : Pf Γ (Order.Compose.Joint.cover p s q) 256
  incl : Pf Γ (sub p q) 256
  idx : Pf Γ (Order.Compose.idx p σ i) 24
  coord : Pf Γ (coordinateF σ) 0
  index : Pf Γ (.mem i σ) 0

theorem Fresh.map (h : Fresh Γ p s q z σ i y a) (e : Force.extend f Γ Δ) :
    Fresh Δ (f p) (f s) (f q) (f z) (f σ) (f i) (f y) (f a) := by
  have c := carry e h.coord
  rw [renCoord] at c
  exact ⟨h.laws.map e,carry e h.one,carry e h.row,carry e h.split,carry e h.incl,
    carry e h.idx,c,carry e h.index⟩

private theorem Fresh.cases (h : Fresh Γ p s q z σ i y a)
    (v : Pf Γ (fires g q τ t j x) 0) (sz : depth Q ≤ 430)
    (old : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (fires (f g) (f p) (f τ) (f t) (f j) (f x)) 96 → Pf Δ (rename f Q) d)
    (new : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (.eq (f τ) (f σ)) 2048 → Pf Δ (.eq (f j) (f i)) 2048 →
      Pf Δ (.eq (f x) (f y)) 2048 → Pf Δ (rename f Q) d) :
    Pf Γ Q (max d 6000+400) := by
  let P := andF (hasF q.succ τ.succ j.succ x.succ 0)
    (tripleF g.succ τ.succ t.succ 0)
  let R := andF (.mem 0 q.succ.succ) (rowF 0 τ.succ.succ j.succ.succ x.succ.succ 1)
  have j₁ := added P Γ
  have j₂ := added R (P :: Γ.map (rename Fin.succ))
  have l := comp j₁ j₂
  let f := Fin.succ ∘ (Fin.succ : Fin n → Fin (n+1))
  let Θ := R :: (P :: Γ.map (rename Fin.succ)).map (rename Fin.succ)
  let L := HF.Formula.mem 0 (f p)
  let M := HF.Formula.mem 0 (f s)
  have z := Hit.mk v (small (dep_fire ..))
  have o := z.opened.left.opened
  have u := (h.map l)
  have lhs := comp l (Force.addContext Θ L)
  have rhs := comp l (Force.addContext Θ M)

  have trig : Pf Θ (tripleF (f g) (f τ) (f t) 1) 24 := carry j₂ z.opened.right.pf
  have fire := Order.Compose.Joint.makeFire (x:=f p) (w:=0) (i:=f j) (u:=f x)
    (get (d:=0) (Γ:=L :: Θ) List.mem_cons_self) (Order.extra L o.right.pf)
    (Order.extra L trig)
  have right : Pf (M :: Θ) (rename f Q) (max d 6000+192) := by
    have u := h.map rhs
    refine compareRow (d:=d) (x:=0) (τ:=f τ) (j:=f j) (u:=f x) (b:=1)
      u.laws.ground.equality u.one u.row (get List.mem_cons_self)
      (Order.extra M o.right.pf) ((depth_rename ..).le.trans sz) ?_
    intro k Ξ ρ ext
    rw [Line.rename_comp]
    exact new (comp rhs ext)
  have left : Pf (L :: Θ) (rename f Q) (max d 6000+192) :=
    pad (old lhs fire) (by omega)
  have step := Decide.Graph.casesOr (Order.Compose.Joint.Ordinals.coverAt u.split o.left.pf)
    ((depth_rename f Q).le.trans sz) left right
  apply pad (d:=max 0 (max 24 (max 2 (max d 6000 + 192)+40)+48)+48) _ (by omega)
  refine z.elim (p:=Q) ?_ sz
  refine z.opened.left.elim (p:=rename Fin.succ Q) ?_
  rw [Line.rename_comp]
  exact (done step).raise (by omega)

private theorem Fresh.exclude (h : Fresh Γ p s q z σ i y a)
    (v : Pf Γ (fires g p τ t j x) 96)
    (ct : Pf Γ (.eq τ σ) 2048) (ji : Pf Γ (.eq j i) 2048) (sz : depth Q ≤ 430) :
    Pf Γ Q (2^111) := by
  have E := h.laws.ground.equality
  have id : ∀ l, Pf Γ (.eq (three p σ i l) (three p τ i l)) 2100 :=
    Fin.cases (pad (E.refl _) (by decide)) (Fin.cases (pad (E.symm ct) (by decide))
      (Fin.cases (pad (E.refl _) (by decide)) (fun k => k.elim0)))
  have ds : depth (Order.Compose.idx (0 : Fin 3) 1 2) ≤ 100 := of_decide_eq_true rfl
  have u := E.substitute _ (ds.trans (by decide)) _ _ id
  rw [renIdx,renIdx] at u
  have k : Hit Γ (Order.Compose.idx p τ i) 6000 :=
    ⟨pad (ap u h.idx) (by omega),of_decide_eq_true rfl⟩
  have l := Hit.mk v (small (dep_fire ..))
  have y := ((k.atSlot j).atSlot x).fresh
  have r : Pf Γ (.mem j i) 6200 := by
    refine pad (l.elim (p:=.mem j i) (e:=6100) ?_ (of_decide_eq_true rfl)) (by decide)
    exact (done ((y.under _).ap l.opened.left.pf).pf).raise (by decide)
  have no := (h.laws.atOrdinal (pad (ordinalDown (ordOfReg (regularAt h.coord)) h.index)
    (by decide))).left
  have bad := ap no.pf (ap (E.mem ji (E.refl _)) r)
  apply (Order.extra (Force.N Q) bad).impI.classical.enlarge _ (by decide)
  simp only [price,K,depth]; omega

private theorem Fresh.same (h : Fresh Γ p s q z σ i y a)
    (old : Pf Γ (consistentF g p p τ t) (2^145))
    (l : Pf Γ (fires g q τ t j x) 0)
    (r : Pf Γ (fires g q τ t j v) 0) :
    Pf Γ (.eq x v) (2^147) := by
  have sm : depth (HF.Formula.eq x v) ≤ 430 := of_decide_eq_true rfl
  refine pad (h.cases (d:=2^146) l sm ?_ ?_) (by decide)
  · intro m Δ f e left
    refine pad ((h.map e).cases (d:=2^145+200) (g:=f g) (τ:=f τ)
      (t:=f t) (j:=f j) (x:=f v) (carry e r) ((depth_rename ..).le.trans sm) ?_ ?_) (by decide)
    · intro o Ξ ρ k right
      have b := comp e k
      have eq := carry b old
      rw [renCons] at eq
      have w := ((Hit.mk eq (small (dep_con ..))).atSlot (ρ (f j))).atSlot (ρ (f x))
      exact pad (((w.left.ap (carry k left)).atSlot (ρ (f v))).ap right).pf (by decide)
    · intro o Ξ ρ k ct ji _
      exact pad ((h.map (comp e k)).exclude (g:=ρ (f g)) (t:=ρ (f t)) (x:=ρ (f x))
        (carry k left) ct ji (of_decide_eq_true rfl)) (by decide)

  · intro m Δ f e ct ji left
    refine pad ((h.map e).cases (d:=2^145+200) (g:=f g) (τ:=f τ)
      (t:=f t) (j:=f j) (x:=f v) (carry e r) ((depth_rename ..).le.trans sm) ?_ ?_) (by decide)
    · intro o Ξ ρ k right
      exact pad ((h.map (comp e k)).exclude right (carry k ct) (carry k ji)
        (of_decide_eq_true rfl)) (by decide)
    · intro o Ξ ρ k _ _ right
      have E := (h.laws.map (comp e k)).ground.equality
      exact pad (E.trans (carry k left) (E.symm right)) (by decide)

theorem Fresh.consistent (h : Fresh Γ p s q z σ i y a)
    (old : Pf Γ (consistentF g p p τ t) (2^145)) :
    Pf Γ (consistentF g q q τ t) (2^148) := by
  let P := fires g.succ.succ q.succ.succ τ.succ.succ t.succ.succ 1 0
  let R := fires g.succ.succ.succ q.succ.succ.succ τ.succ.succ.succ t.succ.succ.succ 2 0
  let Θ := (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have v := Force.comp (up Γ) (up _)
  have k := Force.comp (Force.comp v (Force.addContext Θ P)) (added R (P :: Θ))
  have c := carry k old
  rw [renCons] at c
  have p : Pf (P :: Θ) P 0 := get List.mem_cons_self
  have r := (h.map k).same c (j:=2) (x:=1) (v:=0)
    (carry (added R (P :: Θ)) p) (get List.mem_cons_self)
  exact pad (((done r).imp.all.imp.leftRight (done p).imp).all.all
    (small (dep_con g q q τ t))) (by decide)

theorem Fresh.refineStep (h : Fresh Γ p s q z σ i y a)
    (hist : Pf Γ (history g b) 0) (step : Pf Γ (stepF g b p p) 0)
    (iq : Pf Γ (inLevelF q b) (2^120)) (rq : Pf Γ (Order.Compose.raw q) (2^121)) :
    Pf Γ (stepF g b q p) (2^150) := by
  apply pad (d:=2^149+86) _ (by decide)
  refine Order.Compose.build (d:=2^149) (pad iq (by decide))
    (pad (unpack step).left.pf (by decide)) (pad rq (by decide)) ?_
  intro m Δ f j τ t lt co test
  have start := stepCarry j step
  have hi := carry j hist
  rw [Order.renameHistory] at hi
  have u := h.map j
  have req := Order.Compose.Joint.trigger u.laws.ground hi (unpack start).left.pf lt co
    (unpack start).right.right.left u.incl test
  have same := u.consistent (pad (evalAt start lt co req) (by decide))
  exact pad (shrinkCons u.incl same) (by decide)

end Insert

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
