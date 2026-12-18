import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortEarlier
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortSupply
/-! Recover a ready value together with a covering selector at each checked index. -/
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

open GraphCollect.Assemble.Gap.Early.Index.DC.First
open HeadForcing.Dependent.Transition (validStep validPrefix prefixArgs carryPrefix refinePrefix)
open HeadForcing.Dependent.Transition.Short (belowLink carryLink)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Union.single from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead
variable {A : QuotientRows.Args n} {J I F : Fin n}
attribute [local irreducible] checkAt

open HeadForcing.Dependent.Transition.Short (Rules sameMap)
open private MixedHistory.budget from Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortEarlier

namespace MixedHistory

open HeadForcing.Dependent.Transition (carryHistory refineHistory)
open HeadForcing.Dependent.Transition.Short.Origin (obtainValue)
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem atMember (R : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ca : Pf Γ (checkAt a i) 24) (cj : Pf Γ (checkAt J j) 512)
    (hi : Pf Γ (.mem j i) 48) : Pf Γ (memAt w p J a) (2^245) := by
  have act := Decide.Graph.realiseAt w p R.E R.pair R.zero R.uniq
    (pad ca (by decide)) (pad hi (by decide)) cj
  exact pad (Decide.childMember R.A vp act) (by decide)

private theorem readDecision (R : Rules Γ A.head) (N : Names Γ A X U B T)
    (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vv : Pf Γ (Force.valid A.head v) 512) (vp : Pf Γ (Force.valid A.head p) 512)
    (pv : Pf Γ (edge A.head p v) (2^242))
    (ca : Pf Γ (checkAt a i) 24) (ok : Pf Γ (GoodAt A.head v a s U B T t) (2^247))
    (hi : Pf Γ (.mem j i) 48) (cj : Pf Γ (checkAt J j) 512)
    (cx : Pf Γ (checkAt Y x) 2000) (read : Pf Γ (Link A.head p s J Y) (2^247))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (ready (A.w.map f) (f A.u) (f A.σ) (f A.y) (f j) (f x)) 512 → Pf Δ .bot e) :
    Pf Γ .bot (max e MixedHistory.budget+30000) := by
  have size : depth (Link A.head p s J Y) ≤ 256 :=
    (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2) p
      A.head.carrier A.head.order (three s J Y)).trans (by decide +kernel)
  have m := atMember R vp ca cj hi
  let P := edge A.head p v
  let Q := Link A.head p s J Y
  have k := comp (Force.addContext Γ P) (Force.addContext _ Q)
  have u := R.map k
  have w := carryValid k vp
  have good := refinePrefix u.O (carryValid k vv) w
    (get (.tail _ List.mem_cons_self)) (carryPrefix k ok)
  have law := step u.O w good (pad (carryMem k m) (by decide))
    (y:=Y) (j:=J) (get List.mem_cons_self)
  have body := stepReady (A:=A) (e:=e) u (N.map k) (sameMap k same) w
    (pad (carryCheck k cj) (by decide)) (carryCheck k cx) law (fun i => go (comp k i))
  have cut := Greatest.Permutation.cite (Q:=.bot) (Order.extra P read)
    (size.trans (by decide)) (of_decide_eq_true rfl) body
  exact pad (Greatest.Permutation.cite (Q:=.bot) pv (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) cut) (by unfold MixedHistory.budget; omega)

private theorem coveredValue (L : Protect Γ A i v s z) (R : Rules Γ A.head)
    (N : Names Γ A X U B T) (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vv : Pf Γ (Force.valid A.head v) 512) (vp : Pf Γ (Force.valid A.head p) 512)
    (pv : Pf Γ (edge A.head p v) (2^239))
    (ca : Pf Γ (checkAt a i) 24) (ok : Pf Γ (GoodAt A.head v a s U B T t) (2^247))
    (hi : Pf Γ (.mem j i) 48) (cj : Pf Γ (checkAt J j) 512)
    (read : Pf Γ (Link A.head p s J y) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q x, Pf Δ (Force.valid (A.head.map f) q) 512 →
        Pf Δ (edge (A.head.map f) q (f p)) (2^240) →
        Pf Δ (Force.valid (A.w.map f) x) 512 →
        Pf Δ (ready (A.w.map f) (f A.u) (f A.σ) (f A.y) (f j) x) 512 →
        Pf Δ (covers (A.w.map f) (f z) q x) (2^244) → Pf Δ .bot e) :
    Pf Γ .bot (max e MixedHistory.budget+36000) := by
  have h := atMember R vp ca cj hi
  refine pad (Protect.actual L (e:=max e MixedHistory.budget+30000) N R.E R.O R.A vv vp pv ca ok
    (pad h (by decide)) (pad read (by decide)) ?_) (by unfold MixedHistory.budget; omega)
  intro m Δ f k q x Y vq qp vx _ cx eq cv
  have u := R.map k
  have v' := carryValid k vv
  have p' := carryValid k vp
  have qv := chainJoin u.O v' p' vq qp (carryEdge k pv)
  have link := descendLink u.O p' vq qp (carryLink k read)
  have refl := ap (u.A.here.refl q (f J)) vq
  have good := replace u.A vq (pad refl (by decide)) (pad eq (by decide)) link
  refine readDecision (A:=A.map f) (e:=e) u (N.map k) (sameMap k same) v' vq (pad qv (by decide))
    (carryCheck k ca) (carryPrefix k ok) (carry k hi) (carryCheck k cj)
    cx (pad good (by decide)) ?_
  intro l Ξ g j rd
  have cv' := carry j cv
  rw [coversMap] at cv'
  have q' := carryValid j vq
  have qp' := carryEdge j qp
  have x' := carryValid j vx
  exact go (comp k j) (g q) (g x) q' qp' x' rd cv'

theorem Protect.densePast (L : Protect Γ A i v s z) (R : Rules Γ A.head)
    (N : Names Γ A X U B T) (same : Pf Γ (Same.allChecks A.head) (2^246+31))
    (vv : Pf Γ (Force.valid A.head v) 512) (ca : Pf Γ (checkAt a i) 24)
    (hist : Pf Γ (History A.head v a X s) (2^247))
    (ok : Pf Γ (GoodAt A.head v a s U B T t) (2^247)) :
    DensePast Γ A.head A.w A.u A.σ A.y i z v := by
  intro m d Δ f k p j hi vp pv go
  let price := max d MixedHistory.budget
  have h := refineHistory (R.O.map k) (carryValid k vv) vp
    (pad pv (by decide)) (carryHistory k hist)
  refine pad (HeadForcing.withCheck (Q:=.bot) (d:=price+37000) (R.checks.map k) j
    (of_decide_eq_true rfl) ?_) (by unfold price moveBudget MixedHistory.budget; omega)
  intro l Ξ g r J cj
  have kr := comp k r
  have V := R.map kr
  have a' := carryCheck kr ca
  have v' := carryValid kr vv
  have p' := carryValid r vp
  have hj := carry r hi
  have idx := atMember V p' a' (pad cj (by decide)) hj
  have h' := carryHistory r h
  refine pad (obtainValue (e:=price+36500) V p' idx h' ?_)
    (by unfold price MixedHistory.budget; omega)
  intro o Θ α s' q y vq qp _ read
  have total := comp kr s'
  have later := comp r s'
  have wv := carryValid s' v'
  have wp := carryValid s' p'
  have ep := carryEdge later pv
  have qv := chainJoin (R.O.map total) wv wp vq qp ep
  let P := edge (A.head.map (α ∘ g ∘ f)) q (α (g (f v)))
  have add := Force.addContext Θ P
  have all := comp total add
  refine pad (Greatest.Permutation.cite (Q:=.bot) (e:=price+36400) qv
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by unfold price MixedHistory.budget; omega)
  have vq' := carryValid add vq
  have hi' := carry (comp later add) hi
  have cj' := carryCheck (comp s' add) cj
  have read' := carryLink add read
  refine pad (coveredValue (e:=max d (2^244)+16) (L.map all) (R.map all) (N.map all)
    (sameMap all same) (carryValid all vv) vq' (get List.mem_cons_self)
    (carryCheck all ca) (carryPrefix all ok) hi'
    (pad cj' (by decide)) read' ?_)
    (by unfold price MixedHistory.budget; omega)
  intro b Λ c w r' x vr rq vx ready' cv
  have tail := comp (comp later add) w
  have p'' := carryValid tail vp
  have q'' := carryValid (comp add w) vq
  have qp' := carryEdge (comp add w) qp
  have rp := chainJoin (R.O.map (comp all w)) p'' q'' vr rq qp'
  let Q := edge (A.head.map (c ∘ α ∘ g ∘ f)) r' (c (α (g p)))
  let S := covers (A.w.map (c ∘ α ∘ g ∘ f)) (c (α (g (f z)))) r' x
  have h₁ := comp (Force.addContext Λ Q) (Force.addContext _ S)
  have va := carryValid h₁ vr
  have vs := carryValid h₁ vx
  have out := go (comp tail h₁) r' x va (get (.tail _ List.mem_cons_self))
    vs (Order.extra S (Order.extra Q ready')) (get List.mem_cons_self)
  have h₂ := Greatest.Permutation.cite (Q:=.bot) (Order.extra Q cv)
    ((coversSize ..).trans (by decide)) (of_decide_eq_true rfl) out
  exact pad (Greatest.Permutation.cite (Q:=.bot) rp
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) h₂) (by omega)

theorem rules (paid : Receipt Γ) (O : Force.Preorder Γ w) (D : Foundation.Data Γ w) :
    Rules Γ w :=
  ⟨D,O,paid.basis.ords.ground.equality,paid.basis.pair,paid.zero,paid.basis.unique,paid.checks⟩

theorem equality (scope : Force.extend α (expanded (target (site Ω))) Γ)
    (r : Rules Γ ⟨C,R,α 16⟩) :
    Pf Γ (Same.allChecks ⟨C,R,α 16⟩) (2^246+31) := by
  let Ξ := full (Joint.augment (baseList (site Ω)))
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have k := Select.localExtension (target (site Ω)) Prepared.Bearing.HeadSite.R
  have i := comp (comp k (Prepared.Bearing.HeadSite.localExtension _)) scope
  have cs := (Operation.checks Ξ).map i
  have c := (Order.Compose.Joint.Ordinals.headClosed (setupTheory Λ)).map scope
  have paid : closedAtInput Same.ax ∈ setupTheory Λ :=
    setupKept (collectionKept List.mem_cons_self)
  have u : Decide.Numericity.CheckRules Γ ⟨C,R,α 16⟩ :=
    ⟨r.E,r.A,cs.live,cs.total,Decide.realise _ r.E r.pair r.zero r.uniq,cs.unique⟩
  exact Same.run u ((setupGround Λ).map i) (c _ paid)

/-- Ground coverage suffices for both uses of the bound. -/
theorem Mixing.history (k : Mixing Ω) : HistoryClosure Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D U B T h names i a s v hi ca vv vp hist ok e go
  refine k h names i a s v hi ca vv vp hist ok ?_
  intro m Δ f j z vz cz zt bound
  have r := h.map j
  have R' := rules r.paid r.order r.data
  have v' := carryValid (w:=⟨C,R,α 16⟩) j vv
  have c' := carryCheck j ca
  have ok' := carryPrefix j ok
  have low := Protect.asLower bound (names.map j) r.paid r.order r.data
    (Union.preorderAt r.scope) v' c' ok' vz cz zt
  exact go j z low (Protect.densePast bound R' (names.map j)
    (equality (Ω:=Ω) (C:=f C) (R:=f R) r.scope R') v' c' (carryHistory j hist) ok')

end MixedHistory

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
