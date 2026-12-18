import Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowLabel
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonReturn
import Q5Bounds.Q5.Lower.Frontend.CodeJointProjectedRank

/-! # Density in a selector window

Project the two active labels to the low stage. A single assignment
then supplies a possible hit, and separation selects the least such
index. Project the winning condition again, retaining the chosen row,
then lift it to a common extension of the original condition.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done small)
open Force (Pf Site get ap pad carry comp edge carryEdge carryValid)
open Decide
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Atoms.EqLogic (memAt carryActive)
open Foundation (carryMem)
open Power.Recode
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {B U W M δ K σ c J S : Fin n} {f : Fin n → Fin m} {w : Site n}
    {p h u v r i y z X q t : Fin n} {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)}

open private Listing.lower Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
open Source.Forcing.Realize.Selector (possibleF hitF)
private theorem jointSize (w : Site n) (p r : Fin n) :
    depth (Measure.Pinned.joint w p r) ≤ 430 := of_decide_eq_true rfl

private theorem memberSize (w : Site n) (r y X : Fin n) :
    depth (memAt w r y X) ≤ 86 := Atoms.Mem.memDepth w r y X

attribute [local irreducible] row possibleF Atoms.EqLogic.active memAt assigned hitF Force.valid edge

/-- The density continuation in original coordinates. -/
def Accept (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (B J S σ p X : Fin n)
    (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q y r, Pf Δ (Force.valid (targetSite (f ∘ α)) q) 512 →
    Pf Δ (edge (targetSite (f ∘ α)) q (f p)) 512 →
    Inside Δ (targetSite (f ∘ α)) (f (α 12)) y (2^243) →
    Pf Δ (memAt (targetSite (f ∘ α)) q y (f X)) (2^246) →
    Pf Δ (.mem y (f J)) 0 → Pf Δ (.mem r (f J)) 0 →
    Pf Δ (Force.valid (targetSite (f ∘ α)) r) 512 →
    Pf Δ (edge (targetSite (f ∘ α)) q r) (2^239) →
    Pf Δ (row (f ∘ selectionSlots B S σ (α 14) (α 15)) y r) (2^247) → Pf Δ .bot d

theorem Accept.map (h : Accept Γ α B J S σ p X d) (i : Force.extend f Γ Δ) :
    Accept Δ (f ∘ α) (f B) (f J) (f S) (f σ) (f p) (f X) d := by
  intro k Θ g u q y r vq qp l yx ly lr vr qr row'
  apply h (comp i u) q y r vq qp l yx ly lr vr qr
  rw [selectionMap]
  rw [selectionMap] at row'
  exact row'

private theorem acceptAt (a : Window Γ α B δ K σ c J S)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (un : Universe Γ α U W M)
    (go : Accept Γ α B J S σ p X d)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512) (qp : Pf Γ (edge (targetSite α) q p) 512)
    (qr : Pf Γ (edge (targetSite α) q r) 512)
    (vr : Pf Γ (Force.valid (targetSite α) r) 512) (lr : Pf Γ (.mem r J) (2^108))
    (ys : Pf Γ (.mem y S) 72) (yx : Pf Γ (memAt (targetSite α) r y X) 0)
    (source : Pf Γ (row (selectionSlots B S σ (α 14) (α 15)) y r) (2^246)) :
    Pf Γ .bot (d + 2^122) := by
  let L := HF.Formula.mem y J
  let R := HF.Formula.mem r J
  have i : Force.extend id Γ (L :: R :: Γ) :=
    Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have l := a.ofLabel un (pad ys (by decide))
  have u := Listing.lower (Listing.basis e) vr vq qr yx
  have s := carry i source
  rw [rowMap] at s
  have out := go i q y r (carryValid i vq) (carryEdge i qp) (l.map i)
    (pad (carryMem i u) (by decide)) (get List.mem_cons_self)
    (get (.tail _ List.mem_cons_self)) (carryValid i vr) (pad (carryEdge i qr) (by decide))
    (pad s (by decide))
  exact pad ((out.inlineProof (Order.extra R (a.labelLow (pad ys (by decide))))).inlineProof lr)
    (by omega)

/-- A common extension of p and r suffices. We retain r itself as
the condition in the row and descend the membership test to q. -/
theorem Window.deliver (a : Window Γ α B δ K σ c J S)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (un : Universe Γ α U W M)
    (go : Accept Γ α B J S σ p X d)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512) (cut : LowTag.Cut Γ p c J u)
    (vr : Pf Γ (Force.valid (targetSite α) r) 512) (lr : Pf Γ (.mem r J) (2^108))
    (ru : Pf Γ (edge (targetSite α) r u) (2^239))
    (ys : Pf Γ (.mem y S) 72) (yx : Pf Γ (memAt (targetSite α) r y X) 0)
    (source : Pf Γ (row (selectionSlots B S σ (α 14) (α 15)) y r) (2^246)) :
    Pf Γ .bot (d+2^240) := by
  obtain ⟨region,law⟩ := Common.registered e a.stage.low un.data.high a.stage.order a.stage.below
  let L := HF.Formula.mem r J
  let R := edge (targetSite α) r u
  let Ξ := R :: L :: Γ
  have i : Force.extend id Γ Ξ := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have joint := (region.map i).lift (a:=r) (Greatest.Permutation.Mixed.carryLaw i law)
    (carryValid i vp) (cut.map i).desc (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have answer := (joint.inlineProof (Order.extra L ru)).inlineProof lr
  have h := Hit.mk answer (jointSize ..)
  unfold Measure.Pinned.joint at h
  have k := Union.opening h
  have x := h.opened
  unfold Measure.Pinned.together at x
  have w := carry k source
  rw [rowMap,selectionMap] at w
  have out := acceptAt (q:=0) (r:=r.succ) (y:=y.succ)
    (a.map k) (comp e k) (un.map k) (go.map k)
    (pad x.left.pf (by decide)) (pad x.right.left.pf (by decide)) (pad x.right.right.pf (by decide))
    (carryValid k vr) (carry k lr) (carry k ys) (carryMem k yx) w
  exact pad (h.elim (p:=.bot) (e:=d+2^122) (done out) (of_decide_eq_true rfl)) (by omega)

/-- The only atomic reflection used for a winning hit. Both arguments
are labels from the fixed family level. -/
def Reflects (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    {B δ K σ c J S U W M h r y X : Fin n},
    Window Γ α B δ K σ c J S → Force.extend α (expanded (target (site Ω))) Γ →
    Universe Γ α U W M → LowTag.Cut Γ h c J r →
    Pf Γ (Force.valid (targetSite α) h) 512 → Pf Γ (Force.valid (targetSite α) r) 512 →
    Pf Γ (.mem y S) 512 → Pf Γ (.mem X S) 512 → Pf Γ (memAt (targetSite α) h y X) 96 →
    Pf Γ (memAt (targetSite α) r y X) (2^247)

private theorem winner (a : Window Γ α B δ K σ c J S)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (un : Universe Γ α U W M)
    (D : Reflects Ω) (go : Accept Γ α B J S σ p X d)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512) (cut : LowTag.Cut Γ p c J u)
    (vu : Pf Γ (Force.valid (targetSite α) u) 512) (lu : Pf Γ (.mem u J) 512)
    (xb : Pf Γ (memAt (targetSite α) u X B) (2^245)) (xs : Pf Γ (.mem X S) 512)
    (vh : Pf Γ (Force.valid (targetSite α) h) 512) (hu : Pf Γ (edge (targetSite α) h u) 512)
    (ys : Pf Γ (.mem y S) 72) (ix : Pf Γ (.mem i σ) 51)
    (hit : Hit Γ (hitF (α 14) (α 15) σ h i y X) 72)
    (first : Pf Γ (firstAt (α 14) (α 15) σ S u X i) 256)
    (win : LowTag.Cut Γ h c J r)
    (vr : Pf Γ (Force.valid (targetSite α) r) 512) (lr : Pf Γ (.mem r J) (2^108)) :
    Pf Γ .bot (max d (2^247)+2^241) := by
  have rel : Activity.Compare Γ (targetSite α) J h r :=
    win.compare (w:=targetSite α) un.data.high a.stage.below a.stage.order a.stage.pair
  have ru := rel (Force.sameContext Γ) u vu lu hu
  have yx := D a e un win vh vr (pad ys (by decide)) xs (hitParts (w:=targetSite α) hit).1
  let P := memAt (targetSite α) r y X
  have k := Force.addContext Γ P
  have src := (a.map k).lowRow (comp e k) (un.map k).data.high (win.map k)
    (Order.extra P vu) (Order.extra P lu) (Order.extra P vh) (Order.extra P hu)
    (Order.extra P vr) (Order.extra P ys) (Order.extra P xs) (Order.extra P ix)
    (Order.extra P xb) (hit.under P) (Order.extra P first) (fun _ => get List.mem_cons_self)
  have out := (a.map k).deliver (comp e k) (un.map k) (go.map k) (Order.extra P vp)
    (cut.map k) (Order.extra P vr) (Order.extra P lr) (Order.extra P ru)
    (Order.extra P ys) (get List.mem_cons_self) src
  apply (yx.cut out).enlarge _ (by omega)
  have b : depth P ≤ 86 := memberSize (targetSite α) r y X
  simp only [Force.K,price,depth]
  unfold P at b
  omega

theorem Window.choose (a : Window Γ α B δ K σ c J S)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (un : Universe Γ α U W M)
    (D : Reflects Ω) (paid : closedAtInput possible.rule.sentence ∈ Ω)
    (least : closedAtInput firstRule.sentence ∈ Ω) (go : Accept Γ α B J S σ p X d)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512) (cut : LowTag.Cut Γ p c J u)
    (vu : Pf Γ (Force.valid (targetSite α) u) 512) (lu : Pf Γ (.mem u J) 512)
    (xb : Pf Γ (memAt (targetSite α) u X B) (2^245)) (xs : Pf Γ (.mem X S) 512)
    (ix : Pf Γ (.mem i σ) (2^246))
    (found : Pf Γ (possibleF (α 14) (α 15) σ S u X i) (2^246)) :
    Pf Γ .bot (max d (2^247)+2^242) := by
  refine pad (withLeast (d:=max d (2^247)+2^241+2^112) e paid least a.coord ix found ?_) (by omega)
  intro m Δ f j v lo ready first
  refine pad (possibleOpen (w:=targetSite (f ∘ α)) (d:=max d (2^247)+2^241+2^111)
    (Q:=.bot) (of_decide_eq_true rfl) ready ?_) (by omega)
  intro l Ξ g k h y vh hu ys hit
  have b := (a.map (comp j k)).stage
  refine pad (LowTag.withProjection (w:=targetSite (g ∘ f ∘ α)) (d:=max d (2^247)+2^241)
    (X:=.bot) b.low (un.map (comp j k)).data.high b.below b.order b.pair b.law
    (pad vh (by decide)) (of_decide_eq_true rfl) ?_) (by omega)
  intro z Λ t s r win lr vr _
  have f' := carry (comp k s) first
  rw [firstAtMap] at f'
  have t' := hit.map s
  rw [hitMap] at t'
  have w := comp j (comp k s)
  exact winner (a.map w) (comp e w) (un.map w) D (go.map w)
    (carryValid w vp) (cut.map w) (carryValid w vu) (carry w lu) (carryMem w xb) (carry w xs)
    (pad (carryValid s vh) (by decide)) (pad (carryEdge s hu) (by decide)) (carry s ys)
    (carry (comp k s) lo) t' f' win vr lr

open private Listing.live from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankBoundary
open private partsOfLabel from Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowLabel

theorem Window.below (a : Window Γ α B δ K σ c J S)
    (ys : Pf Γ (.mem y S) 48) :
    Pf Γ (GraphKit.Orders.inLevelF y σ) (2^200) := by
  have yl := Order.Compose.inOfMem a.family.low.lev (partsOfLabel a (pad ys (by decide))).1
  have l := a.stage.low.below (pad a.upper (by decide))
  exact pad (Order.Compose.mono l.ground l.ordinal l.existsLevel a.lower yl) (by decide)

private theorem bothLabels (a : Window Γ α B δ K σ c J S) (un : Universe Γ α U W M)
    (xb : Pf Γ (Atoms.EqLogic.active (targetSite α) p X B) 512)
    (tx : Pf Γ (Atoms.EqLogic.active (targetSite α) p t X) 512) :
    Pf Γ (.mem X S) (2^112) ∧ Pf Γ (.mem t S) (2^112) := by
  have xk := Activity.child a.family.low a.family.inside xb
  have nx := Listing.live un.data a.family.live xb
  let P := HF.Formula.mem X K
  have j := Force.addContext Γ P
  have small : Pf (P :: Γ) P 512 := get List.mem_cons_self
  have tk := (Activity.child (a.family.low.map j) small (Order.extra P tx)).inlineProof xk
  have nt := Listing.live un.data nx tx
  exact ⟨pad (a.putLabel xk (pad nx (by decide))) (by decide),
    pad (a.putLabel tk (pad nt (by decide))) (by decide)⟩

private theorem twoSteps (a : Window Γ α B δ K σ c J S)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (un : Universe Γ α U W M)
    (cut : LowTag.Cut Γ p c J u) (vu : Pf Γ (Force.valid (targetSite α) u) 512)
    (xb : Pf Γ (Atoms.EqLogic.active (targetSite α) p X B) 512)
    (tx : Pf Γ (Atoms.EqLogic.active (targetSite α) p t X) 512) :
    Pf Γ (memAt (targetSite α) u X B) (2^245) ∧
    Pf Γ (memAt (targetSite α) u t X) (2^245) := by
  have rel : Activity.Compare Γ (targetSite α) J p u :=
    cut.compare (w:=targetSite α) un.data.high a.stage.below a.stage.order a.stage.pair
  have upper := Activity.project a.stage.low rel vu a.stage.inside xb
  have mid := Activity.child a.stage.low a.stage.inside xb
  let P := HF.Formula.mem X J
  have j := Force.addContext Γ P
  have small : Pf (P :: Γ) P 512 := get List.mem_cons_self
  have lower := (Activity.project (a.stage.low.map j) (rel.map j)
    (Order.extra P vu) small (Order.extra P tx)).inlineProof mid
  exact ⟨pad (Decide.childMember (Listing.basis e) vu upper) (by decide),
    pad (Decide.childMember (Listing.basis e) vu lower) (by decide)⟩

attribute [local semireducible] hitF assigned memAt Force.valid edge
private theorem initialHit (e : Force.extend α (expanded (target (site Ω))) Γ)
    (vu : Pf Γ (Force.valid (targetSite α) u) 512)
    (tx : Pf Γ (memAt (targetSite α) u t X) (2^245)) (ts : Pf Γ (.mem t S) 48)
    (vh : Pf Γ (Force.valid (targetSite α) h) 512)
    (hu : Pf Γ (edge (targetSite α) h u) 512)
    (entry : Pf Γ (assigned (targetSite α) σ h i t) 512) :
    Pf Γ (possibleF (α 14) (α 15) σ S u X i) (2^246) := by
  have move := Listing.lower (Listing.basis e) vu vh hu tx
  have hit : Pf Γ (hitF (α 14) (α 15) σ h i t X) (2^245+32) := by
    change Pf Γ (andF (memAt (targetSite α) h t X) (assigned (targetSite α) σ h i t)) (2^245+32)
    have b : depth (memAt (targetSite α) h t X) ≤ 86 := Atoms.Mem.memDepth ..
    have c := assignedSize (targetSite α) σ h i t
    exact pad (move.andI entry (by rw [price,depth_and]; unfold Force.K; omega)) (by decide)
  exact pad (possibleIntro (w:=targetSite α) (σ:=σ) (S:=S) (X:=X) (i:=i) (d:=2^245+32)
    (pad vh (by decide)) (pad hu (by decide)) (pad ts (by decide)) hit) (by decide)

attribute [local irreducible] hitF assigned memAt Force.valid edge
private theorem project (a : Window Γ α B δ K σ c J S)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (un : Universe Γ α U W M)
    (D : Reflects Ω) (paid : closedAtInput possible.rule.sentence ∈ Ω)
    (least : closedAtInput firstRule.sentence ∈ Ω)
    (R : Common.Roster Γ (targetSite α) S J σ) (go : Accept Γ α B J S σ p X d)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (xb : Pf Γ (Atoms.EqLogic.active (targetSite α) p X B) 512)
    (tx : Pf Γ (Atoms.EqLogic.active (targetSite α) p t X) 512) :
    Pf Γ .bot (max d (2^247)+2^244) := by
  obtain ⟨xs,ts⟩ := bothLabels a un xb tx
  refine pad (LowTag.withProjection (w:=targetSite α) (d:=max d (2^247)+2^243)
    (X:=.bot) a.stage.low un.data.high a.stage.below a.stage.order a.stage.pair a.stage.law
    vp (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f j u cut lu vu _
  obtain ⟨upper,lower⟩ := twoSteps (a.map j) (comp e j) (un.map j) cut vu
    (carryActive j xb) (carryActive j tx)
  let Ξ := [HF.Formula.mem (f X) (f S), .mem (f t) (f S), .mem u (f J)] ++ Δ
  have k : Force.extend id Δ Ξ := Atoms.EqLogic.keep fun _ h => List.mem_append_right _ h
  have v : Force.extend f Γ Ξ := comp (f:=f) (g:=id) j k
  have l : Pf Ξ (.mem (f X) (f S)) 512 := get List.mem_cons_self
  have r : Pf Ξ (.mem (f t) (f S)) 48 := get (.tail _ List.mem_cons_self)
  have s : Pf Ξ (.mem u (f J)) 512 := get (.tail _ (.tail _ List.mem_cons_self))
  have out : Pf Ξ .bot (max (max d (2^247)+2^242) (2^246)+2^241) := by
    refine R (d:=max d (2^247)+2^242) v (f t) u r (pad s (by decide)) (carryValid k vu) ?_
    intro l' Λ g w h i ix _ vh hu assigned'
    have path := comp v w
    have ext := comp k w
    have e' := comp e path
    have hit := initialHit (α:=g ∘ f ∘ α) e' (carryValid ext vu)
      (carryMem ext lower) (carry w r) vh hu assigned'
    exact (a.map path).choose e' (un.map path) D paid least (go.map path) (carryValid path vp)
      (cut.map ext) (carryValid ext vu) (carry w s) (carryMem ext upper) (carry w l)
      (pad ix (by decide)) hit
  refine pad (out.supplyAll le_rfl (e:=2^112) ?_) (by omega)
  intro F h
  simp only [Ξ, List.cons_append, List.nil_append, List.mem_cons] at h
  rcases h with rfl | rfl | rfl | h
  · exact carry j xs
  · exact carry j ts
  · exact pad lu (by decide)
  · exact get h

theorem Window.dense (a : Window Γ α B δ K σ c J S)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (un : Universe Γ α U W M)
    (D : Reflects Ω) (paid : closedAtInput possible.rule.sentence ∈ Ω)
    (least : closedAtInput firstRule.sentence ∈ Ω)
    (R : Common.Roster Γ (targetSite α) S J σ) (go : Accept Γ α B J S σ p X d)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (xb : Pf Γ (Atoms.EqLogic.active (targetSite α) p X B) (2^246))
    (tx : Pf Γ (Atoms.EqLogic.active (targetSite α) p t X) 512) :
    Pf Γ .bot (d+2^248) := by
  let P := Atoms.EqLogic.active (targetSite α) p X B
  have j := Force.addContext Γ P
  have R' : Common.Roster (P :: Γ) (targetSite α) S J σ :=
    fun k => R (comp j k)
  have out := project (a.map j) (comp e j) (un.map j) D paid least R' (go.map j)
    (Order.extra P vp) (get List.mem_cons_self) (Order.extra P tx)
  apply (xb.cut out).enlarge _ (by omega)
  have b := Atoms.EqLogic.activeDepth (targetSite α) p X B
  simp only [Force.K,price,depth]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
end
