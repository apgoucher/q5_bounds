import Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowDescentRule
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonLift
import Q5Bounds.Q5.Lower.Frontend.CodeHeadEquality
import Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowLabel
import Q5Bounds.Q5.Lower.Frontend.CodeSiteBoundedNameUse
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionPreorder
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionProjection
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonDecision

/-! # Synchronizing low cuts and full refinements

A refinement of a projected condition first projects below the same
condition. It therefore has a low part compatible with the original
full condition. We use this twice, on opposite sides of a membership
test, with a single choice of cutoff throughout. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (cutF dep_cut)
open Order.Compose (Hit Goal done small)
open Force (Pf Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {B U W M δ K σ c J S : Fin n} {f : Fin n → Fin m} {w : Site n}
    {p h u v r i x y z X q t b : Fin n} {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)}

open Measure.Pinned (joint together)
open Power.Recode
open Decide
open private Listing.lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
namespace Descent

structure World (Γ : List (HF.Formula n)) (w : Site n) (c J b M : Fin n) : Prop where
  area : Common.Region Γ w c J b M
  change : Order.closed n Order.Change.law ∈ Γ
  project : Order.closed n LowTag.law ∈ Γ
  data : Foundation.Data Γ w
  pre : Force.Preorder Γ w

theorem World.map (a : World Γ w c J b M) (i : Force.extend f Γ Δ) :
    World Δ (w.map f) (f c) (f J) (f b) (f M) :=
  ⟨a.area.map i,Greatest.Permutation.Mixed.carryLaw i a.change,
    DecoderArithmetic.Values.closedMap i a.project,a.data.map i,a.pre.map i⟩

theorem World.compare (a : World Γ w c J b M) (cut : LowTag.Cut Γ p c J r) :
    Activity.Compare Γ w J p r :=
  cut.compare (w:=w) a.area.hi a.area.lt a.area.table a.area.pair

private theorem lowEdge (a : World Γ w c J b M)
    (cut : LowTag.Cut Γ p c J r) (second : LowTag.Cut Γ t c J q)
    (vp : Pf Γ (Force.valid w p) 512) (vr : Pf Γ (Force.valid w r) 512)
    (tr : Pf Γ (edge w t r) 512) : Pf Γ (edge w q r) (2^240) := by
  have low := (cut.projects (w:=w) a.area.hi a.area.lt a.area.table a.area.pair vp).1
  have i := Force.addContext Γ (HF.Formula.mem r J)
  have l := a.compare second i r (carryValid i vr) (get List.mem_cons_self) (carryEdge i tr)
  exact pad (l.inlineProof low) (by decide)

private theorem joined (a : World Γ w c J b M)
    (cut : LowTag.Cut Γ p c J r) (second : LowTag.Cut Γ t c J q)
    (vp : Pf Γ (Force.valid w p) 512) (vr : Pf Γ (Force.valid w r) 512)
    (tr : Pf Γ (edge w t r) 512) (low : Pf Γ (.mem q J) (2^108)) :
    Hit Γ (joint w p q) (2^241) := by
  let P := HF.Formula.mem q J
  let E := edge w q r
  have i := Force.addContext Γ P
  have j := Force.addContext (P :: Γ) E
  have l := comp i j
  have g := (a.map l).area.lift (r:=p) (p:=r) (a:=q) (a.map l).change
    (carryValid l vp) (cut.map l).desc (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have e := lowEdge a cut second vp vr tr
  exact ⟨pad ((g.inlineProof (Order.extra P e)).inlineProof low) (by decide),of_decide_eq_true rfl⟩

theorem World.fork (a : World Γ w c J b M)
    (cut : LowTag.Cut Γ p c J r) (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (vt : Pf Γ (Force.valid w t) 512)
    (tr : Pf Γ (edge w t r) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q u, LowTag.Cut Δ (f t) (f c) (f J) q → Pf Δ (Force.valid (w.map f) q) 512 →
        Pf Δ (Force.valid (w.map f) u) 512 → Pf Δ (edge (w.map f) u (f p)) 512 →
        Pf Δ (edge (w.map f) u q) 512 → Pf Δ .bot d) : Pf Γ .bot (max d (2^241)+2^109) := by
  refine pad (LowTag.withProjection (w:=w) (X:=.bot) (d:=max d (2^241)+48)
    a.area.lo a.area.hi a.area.lt a.area.table a.area.pair a.project vt
    (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f i q second low vq _
  have h := joined (a.map i) (cut.map i) second (carryValid i vp) (carryValid i vr)
    (carryEdge i tr) low
  let R := together ((w.map f).map Fin.succ) 0 (f p).succ q.succ
  have j := Order.added R Δ
  have vq' := carryValid j vq
  have g := go (comp i j) q.succ 0 (second.map j) vq'
    (pad h.opened.left.pf (by decide)) (pad h.opened.right.left.pf (by decide))
    (pad h.opened.right.right.pf (by decide))
  exact pad (h.elim (p:=.bot) (e:=d) (done g) (of_decide_eq_true rfl)) (by omega)

/-- The second child can depend on a refinement of the original condition. -/
def Matches (Γ : List (HF.Formula n)) (w : Site n) (c J x y : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ z r v, LowTag.Cut Δ z (f c) (f J) r →
    Pf Δ (Force.valid (w.map f) z) 512 → Pf Δ (Force.valid (w.map f) r) 512 →
    Pf Δ (Atoms.EqLogic.active (w.map f) z v (f y)) 512 → Pf Δ (eqAt (w.map f) z (f x) v) 512 →
    Pf Δ (eqAt (w.map f) r (f x) v) (2^246+2^245)

theorem Matches.map (h : Matches Γ w c J x y) (i : Force.extend f Γ Δ) :
    Matches Δ (w.map f) (f c) (f J) (f x) (f y) := fun j => h (comp i j)

/-- After the first lift the common refinement forces the membership in question. -/
def Fetch (Γ : List (HF.Formula n)) (w : Site n) (c J p t x y : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q u, LowTag.Cut Δ (f t) (f c) (f J) q → Pf Δ (Force.valid (w.map f) q) 512 →
      Pf Δ (Force.valid (w.map f) u) 512 → Pf Δ (edge (w.map f) u (f p)) 512 →
      Pf Δ (edge (w.map f) u q) 512 → Pf Δ (memAt (w.map f) u (f x) (f y)) (2^245)

private theorem returnHit (a : World Γ w c J b M) (h : Matches Γ w c J x y)
    (cut : LowTag.Cut Γ t c J q) (vt : Pf Γ (Force.valid w t) 512)
    (vq : Pf Γ (Force.valid w q) 512) (vz : Pf Γ (Force.valid w z) 512)
    (zq : Pf Γ (edge w z q) (Force.T+5)) (low : Pf Γ (.mem y J) 512)
    (obs : Pf Γ (Atoms.EqLogic.active w z v y) 512) (eq : Pf Γ (eqAt w z x v) 512)
    (no : Pf Γ (notMem w t x y) 512) : Pf Γ .bot (2^246+2^245+2^241) := by
  let P := edge w z q
  have j := Force.addContext Γ P
  have g : Pf (P :: Γ) .bot (2^246+2^245+2^110) := by
    refine pad ((a.map j).fork (d:=2^246+2^245+1000) (t:=z) (cut.map j)
      (carryValid j vt) (carryValid j vq) (carryValid j vz) (get List.mem_cons_self) ?_) (by decide)
    intro k Ξ f i r u second vr vu ut ur
    have l := comp j i
    have D := a.map l
    have e := h l (f z) r (f v) second (carryValid l vz) vr (carryActive l obs) (carryEq l eq)
    have onRow := Activity.project D.area.lo (D.compare second) vr (carry l low) (carryActive l obs)
    have m := assignChild D.data vr (pad onRow (by decide)) e
    have answer := Listing.lower D.data vr vu ur m
    exact pad (denyMem vu ut (carryNotMem l no) answer) (by decide)
  apply (zq.cut g).enlarge _ (by decide)
  exact of_decide_eq_true rfl

theorem clash (a : World Γ w c J b M)
    (cut : LowTag.Cut Γ p c J r) (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (vt : Pf Γ (Force.valid w t) 512)
    (tr : Pf Γ (edge w t r) 512) (low : Pf Γ (.mem y J) 512)
    (h : Matches Γ w c J x y) (g : Fetch Γ w c J p t x y)
    (no : Pf Γ (notMem w t x y) 512) : Pf Γ .bot (2^246+2^245+2^242) := by
  refine pad (a.fork (d:=2^246+2^245+2^241+160) cut vp vr vt tr ?_) (by decide)
  intro k Ξ f i q u second vq vu up uq
  have yes := g i q u second vq vu up uq
  have self := Force.self (a.map i).data.order (pad vu (by decide))
  refine pad (Foundation.witness (k:=2^246+2^245+2^241) yes (pad vu (by decide)) self ?_) (by decide)
  intro s Θ l j z v vz zu obs eq
  have D := a.map (comp i j)
  have vq' := carryValid j vq
  have vu' := carryValid j vu
  have zq := Foundation.chain D.data (pad vq' (by decide)) (pad vu' (by decide))
    (pad vz (by decide)) zu (carryEdge j uq)
  have vt' := carryValid (comp i j) vt
  have no' := carryNotMem (comp i j) no
  exact returnHit D (h.map (comp i j)) (second.map j) vt'
    vq' vz zq (carry (comp i j) low) obs eq no'

open private Common.follow from Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonDecision

private theorem fromChild (a : World Γ w c J b M)
    (vp : Pf Γ (Force.valid w p) 512) (low : Pf Γ (.mem X J) 512)
    (eq : Pf Γ (eqAt w p X y) Force.T) (obs : Pf Γ (Atoms.EqLogic.active w t x X) 512) :
    Fetch Γ w c J p t x y := by
  intro m Δ f i q u second vq vu up uq
  have D := a.map i
  have projected := Activity.project D.area.lo (D.compare second) vq (carry i low) (carryActive i obs)
  have live := Common.follow D.pre vq vu uq projected
  let P := Atoms.EqLogic.active (w.map f) u (f x) (f X)
  let Q := eqAt (w.map f) (f p) (f X) (f y)
  have j := comp (Force.addContext Δ P) (Force.addContext (P :: Δ) Q)
  have v := carryValid i vp
  have g : Pf (Q :: P :: Δ) (memAt (w.map f) u (f x) (f y)) (Force.T+7) :=
    Foundation.includeChild (w:=w.map f) (p:=f p) (x:=f X) (y:=f y) (z:=f x) (D.data.map j)
    (Order.extra Q (Order.extra P v)) (Order.extra Q (Order.extra P vu))
    (Order.extra Q (Order.extra P up))
    (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
  apply ((g.impI.impI.mp live).mp (carryEq i eq)).enlarge _ (by decide)
  have h := Atoms.EqLogic.activeDepth (w.map f) u (f x) (f X)
  have s := Atoms.EqLogic.eqDepth (w.map f) (f p) (f X) (f y)
  have l : depth (memAt (w.map f) u (f x) (f y)) ≤ 86 := Atoms.Mem.memDepth ..
  simp only [P,Q,price,depth,Force.K]
  omega

def ChildMatches (Γ : List (HF.Formula n)) (w : Site n) (c J X y : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ s x, Pf Δ (Atoms.EqLogic.active (w.map f) s x (f X)) 512 →
      Matches Δ (w.map f) (f c) (f J) x (f y)

set_option maxHeartbeats 700000 in
private theorem atChild {s : Fin n} (a : World Γ w c J b M)
    (cut : LowTag.Cut Γ p c J r) (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (vs : Pf Γ (Force.valid w s) 512)
    (sr : Pf Γ (edge w s r) 512)
    (low : Pf Γ (.mem X J) 512) (other : Pf Γ (.mem y J) 512)
    (eq : Pf Γ (eqAt w p X y) Force.T) (obs : Pf Γ (Atoms.EqLogic.active w s x X) 512)
    (matchRows : Matches Γ w c J x y) :
    Pf Γ (memAt w s x y) (2^246+2^245+2^243) := by
  refine pad (Decide.regular (σ:=SetArithmetic.two x y) (d:=2^246+2^245+2^242+12)
    a.data vs (.mem 0 1) (by decide) ?_) (by decide)
  intro m Δ f i t vt ts no
  rw [SetArithmetic.two_map] at no
  have D := a.map i
  have tr := Foundation.chain D.data (pad (carryValid i vr) (by decide))
    (pad (carryValid i vs) (by decide)) (pad vt (by decide)) ts (carryEdge i sr)
  let L := edge (w.map f) t (f r)
  let P := Atoms.EqLogic.active (w.map f) t (f x) (f X)
  have live : Pf Δ P (2^240) :=
    Force.active_down (x:=f x) (y:=f X) D.pre (carryValid i vs) vt (pad ts (by decide)) (carryActive i obs)
  have j := comp (Force.addContext Δ L) (Force.addContext (L :: Δ) P)
  have k := comp i j
  have stage : World (P :: L :: Δ) (w.map f) (f c) (f J) (f b) (f M) := a.map k
  have vp' := carryValid k vp
  have vr' := carryValid k vr
  have eq' := carryEq k eq
  have g : Fetch (P :: L :: Δ) (w.map f) (f c) (f J) (f p) t (f x) (f y) :=
    fun j => fromChild (x:=f x) (t:=t) stage vp' (carry k low)
      eq' (get List.mem_cons_self) j
  have denial := carryNotMem (w:=w.map f) (p:=t) (x:=f x) (y:=f y) j no
  have vt' := carryValid j vt
  have bad := clash stage (cut.map k) vp' vr' vt'
    (get (.tail _ List.mem_cons_self)) (carry k other) (matchRows.map k) g denial
  apply ((bad.impI.impI.mp tr).mp live).enlarge _ (by decide)
  have l := Atoms.EqLogic.edgeDepth (w.map f) t (f r)
  have h := Atoms.EqLogic.activeDepth (w.map f) t (f x) (f X)
  simp only [P,L,price,depth,Force.K]
  omega

open Atoms.EqLogic (included)
open HeadForcing.Normal (includeVia)

theorem side (a : World Γ w c J b M)
    (cut : LowTag.Cut Γ p c J r) (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (low : Pf Γ (.mem X J) 512) (other : Pf Γ (.mem y J) 512)
    (eq : Pf Γ (eqAt w p X y) Force.T) (test : ChildMatches Γ w c J X y) :
    Pf Γ (included w r X y) (2^246+2^245+2^243+14) := by
  apply includeVia
  intro m Δ f i s x vs sr obs
  exact atChild (a.map i) (cut.map i) (carryValid i vp) (carryValid i vr) vs sr
    (carry i low) (carry i other) (carryEq i eq) obs (test i s x obs)

theorem equality (a : World Γ w c J b M) (cut : LowTag.Cut Γ p c J r)
    (vp : Pf Γ (Force.valid w p) 512) (vr : Pf Γ (Force.valid w r) 512)
    (low : Pf Γ (.mem x J) 512) (other : Pf Γ (.mem y J) 512)
    (eq : Pf Γ (eqAt w p x y) 512) (left : ChildMatches Γ w c J x y)
    (right : ChildMatches Γ w c J y x) :
    Pf Γ (eqAt w r x y) (2^246+2^245+2^243+24) := by
  have l := side a cut vp vr low other (pad eq (by decide)) left
  have h := side a cut vp vr other low (a.data.symmetry vp eq) right
  let Δ := included w r y x :: included w r x y :: Γ
  have i : Force.extend id Γ Δ := Atoms.EqLogic.keep (fun _ h => .tail _ (.tail _ h))
  have e : Pf Δ (eqAt w r x y) (2^241+30) := Atoms.EqLogic.merge
    (p:=r) (x:=x) (y:=y) (w:=w) (a.data.map i).expand (carryValid i vr)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply ((e.impI.impI.mp l).mp h).enlarge _ (by decide)
  have h := Atoms.EqLogic.inclDepth w r x y
  have k := Atoms.EqLogic.inclDepth w r y x
  have s := Atoms.EqLogic.eqDepth w r x y
  simp only [price,depth,Force.K]
  omega

/- The induction is on the first name. For the reverse inclusion, use
   the hypothesis on the child supplied by the membership witness. -/
def hypothesis (w : Site n) (c J x : Fin n) :=
  let s := (w.map Fin.succ).map Fin.succ
  HF.Formula.all (.all (.imp (Atoms.EqLogic.active s 0 1 x.succ.succ)
    (claim s c.succ.succ J.succ.succ 1)))

theorem matrixMap (f : Fin n → Fin m) :
    rename f (matrix w c J x y p q) =
      matrix (w.map f) (f c) (f J) (f x) (f y) (f p) (f q) := by
  simp only [matrix,Force.valid,rename,Order.Compose.renCut,Atoms.EqLogic.renEq]
  rfl

theorem claimMap (f : Fin n → Fin m) :
    rename f (claim w c J x) = claim (w.map f) (f c) (f J) (f x) := by
  simp only [claim,rename,matrixMap]
  rfl

theorem hypothesisSize (w : Site n) (c J x : Fin n) :
    depth (hypothesis w c J x) ≤ 98 := by
  let s := (w.map Fin.succ).map Fin.succ
  have h := Atoms.EqLogic.activeDepth s 0 1 x.succ.succ
  have l := claimSize s c.succ.succ J.succ.succ 1
  simp only [hypothesis,depth]
  unfold s at h l
  omega

theorem hypothesisMap (f : Fin n → Fin m) :
    rename f (hypothesis w c J x) = hypothesis (w.map f) (f c) (f J) (f x) := by
  simp only [hypothesis,rename,claimMap]
  rfl

private theorem childClaim (ih : Pf Γ (hypothesis w c J x) 0)
    (obs : Pf Γ (Atoms.EqLogic.active w p v x) 512) : Pf Γ (claim w c J v) 513 := by
  have h := (Hit.mk ih (small (hypothesisSize ..))).atSlot v
  rw [rename,rename,claimMap] at h
  have g := h.atSlot p
  rw [rename,claimMap] at g
  exact (g.ap obs).pf

private theorem specialize (a : Pf Γ (claim w c J x) d) (y p q : Fin n) :
    Hit Γ (matrix w c J x y p q) (d+6) := by
  have h := (Hit.mk a (small (claimSize ..))).atSlot y
  rw [rename,rename,matrixMap] at h
  have g := h.atSlot p
  rw [rename,matrixMap] at g
  have l := g.atSlot q
  rw [matrixMap] at l
  exact l

private theorem useClaim (a : Pf Γ (claim w c J x) 513)
    (cut : LowTag.Cut Γ p c J q) (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (low : Pf Γ (.mem x J) (2^102)) (other : Pf Γ (.mem y J) (2^102))
    (eq : Pf Γ (eqAt w p x y) Force.T) : Pf Γ (eqAt w q x y) (Force.T+1) := by
  have g := specialize a y p q
  exact ((((((g.ap low).ap other).ap vp).ap vq).ap cut.desc.pf).ap eq).pf

theorem withClaim (a : World Γ w c J b M) (test : Pf Γ (claim w c J x) 513)
    (low : Pf Γ (.mem x J) (2^102)) (other : Pf Γ (.mem y J) 512) :
    Matches Γ w c J x y := by
  intro m Δ f i z r v cut vz vr obs eq
  have h := carry i test
  rw [claimMap] at h
  have l := Activity.child (a.map i).area.lo (carry i other) obs
  exact pad (useClaim h cut vz vr (carry i low) l (pad eq (by decide))) (by decide)

private theorem symm (A : Foundation.Data Γ w) (v : Pf Γ (Force.valid w p) 512)
    (e : Pf Γ (eqAt w p x y) (Force.T+1)) : Pf Γ (eqAt w p y x) (2^245+1) := by
  have j := Force.addContext Γ (eqAt w p x y)
  have h := (A.map j).symmetry (x:=x) (y:=y) (carryValid j v) (get List.mem_cons_self)
  exact h.inlineProof e

theorem matchesBoth (a : World Γ w c J b M)
    (ih : Pf Γ (hypothesis w c J x) 0) (low : Pf Γ (.mem x J) 512)
    (other : Pf Γ (.mem y J) 512) :
    ChildMatches Γ w c J x y ∧ ChildMatches Γ w c J y x := by
  constructor
  · intro m Δ f i s u obs
    have h := carry i ih
    rw [hypothesisMap] at h
    have l := Activity.child (a.map i).area.lo (carry i low) obs
    intro m₁ Θ g j
    exact withClaim (a.map i) (childClaim h obs) l (carry i other) j
  · intro m Δ f i s u obs k Ξ g j z r v cut vz vr live eq
    have h := carry (comp i j) ih
    rw [hypothesisMap] at h
    have l := Activity.child (a.map i).area.lo (carry i other) obs
    have D := a.map (comp i j)
    have t := Activity.child D.area.lo (carry (comp i j) low) live
    have e := useClaim (childClaim h live) cut vz vr t (carry j l) (D.data.symmetry vz eq)
    exact pad (symm D.data vr e) (by decide)

private theorem proveMatrix (a : World Γ w c J b M) (ih : Pf Γ (hypothesis w c J x) 0)
    (y p q : Fin n) : Goal Γ (matrix w c J x y p q) (2^246+2^245+2^243+36) := by
  let Δ := eqAt w p x y :: cutF p c q :: Force.valid w q :: Force.valid w p ::
    HF.Formula.mem y J :: HF.Formula.mem x J :: Γ
  have i : Force.extend id Γ Δ := Atoms.EqLogic.keep fun _ h =>
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))
  have D : World Δ w c J b M := a.map i
  have p₁ : Pf Δ (Force.valid w p) 512 := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have p₂ : Pf Δ (Force.valid w q) 512 := get (.tail _ (.tail _ List.mem_cons_self))
  have h : LowTag.Cut Δ p c J q := ⟨D.area.lo,⟨get (.tail _ List.mem_cons_self),
    small (dep_cut ..)⟩,LowTag.proveAll D.area.lo.ground D.project⟩
  have low : Pf Δ (.mem x J) 512 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  have other : Pf Δ (.mem y J) 512 :=
    get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have ih' : Pf Δ (hypothesis w c J x) 0 := ih.weaken (fun _ h =>
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))))
  obtain ⟨l,r⟩ := matchesBoth D ih' low other
  have u := equality D h p₁ p₂ low other (get List.mem_cons_self) l r
  exact (done u).imp.imp.imp.imp.imp.imp

private theorem step (a : World Γ w c J b M) (ih : Pf Γ (hypothesis w c J x) 0) :
    Pf Γ (claim w c J x) (2^246+2^245+2^243+48) := by
  have i : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
    fun _ h => List.mem_map_of_mem h
  have j : Force.extend Fin.succ (Γ.map (rename Fin.succ))
      ((Γ.map (rename Fin.succ)).map (rename Fin.succ)) :=
    fun _ h => List.mem_map_of_mem h
  have k : Force.extend Fin.succ ((Γ.map (rename Fin.succ)).map (rename Fin.succ))
      (((Γ.map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)) :=
    fun _ h => List.mem_map_of_mem h
  have l := comp (comp i j) k
  have t := carry l ih
  rw [hypothesisMap] at t
  have g : Goal Γ (claim w c J x) (2^246+2^245+2^243+48) :=
    (proveMatrix (a.map l) t 2 1 0).all.all.all
  exact g (small (claimSize ..))

open Foundation.Chain (box activeProgress ofOrdinary)
open Line.Ground (inductionF progressiveF beforeF)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

private theorem progress (a : World Γ w c J b M) :
    Pf Γ (activeProgress w (test w c J)) (2^246+2^245+2^243+54) := by
  have h : Foundation.Chain.children w (test w c J) = hypothesis (w.map Fin.succ) c.succ J.succ 0 := by
    rw [Foundation.Chain.children,Foundation.Chain.eval,test,claimMap]
    rfl
  rw [activeProgress,h]
  let P := hypothesis (w.map Fin.succ) c.succ J.succ 0
  have i := Order.added P Γ
  have g := step (x:=0) (a.map i) (get List.mem_cons_self)
  have u := hypothesisSize (w.map Fin.succ) c.succ J.succ 0
  have v := testSize w c J
  have z : Goal Γ (.all (.imp P (test w c J))) (2^246+2^245+2^243+54) :=
    (done g).imp.all
  exact z (by simp only [P,depth]; omega)

private theorem ordinary (h : GroundRules.Ready Γ [descentRule]) (w : Site n) (c J : Fin n) :
    Pf Γ (inductionF (box (box (test w c J)))) 10 := by
  let σ : Fin 5 → Fin n := Fin.cases w.carrier (Fin.cases w.order (three w.names c J))
  have u := h.induct (P:=box (box (test (n:=5) ⟨0,1,2⟩ 3 4)))
    (a:=by decide) (s:=boxSize ..) List.mem_cons_self σ
  simp only [inductionF,progressiveF,beforeF,box,test,Line.rename_and,rename,claimMap] at u ⊢
  exact u

theorem proofAt (a : World Γ w c J b M) (h : GroundRules.Ready Γ [descentRule]) (x : Fin n) :
    Pf Γ (claim w c J x) (2^246+2^245+2^243+57) := by
  have k := ofOrdinary (s:=w) a.area.lo.ground.equality ((testSize w c J).trans (by decide))
    (ordinary h w c J)
  have t := ap k (progress a)
  have s : depth (.all (test w c J)) ≤ 430 := by
    rw [depth]; have := testSize w c J; omega
  have g := (Hit.mk t s).atSlot x
  rw [test,claimMap] at g
  exact g.pf

private theorem membership (a : World Γ w c J b M)
    (cut : LowTag.Cut Γ p c J r) (vp : Pf Γ (Force.valid w p) 512) (vr : Pf Γ (Force.valid w r) 512)
    (test : Pf Γ (claim w c J x) 513)
    (low : Pf Γ (.mem x J) 512) (other : Pf Γ (.mem y J) 512)
    (yes : Pf Γ (memAt w p x y) 96) :
    Pf Γ (memAt w r x y) (2^246+2^245+2^242+16) := by
  have g : Matches Γ w c J x y := withClaim a test (pad low (by decide)) other
  refine pad (Decide.regular (σ:=SetArithmetic.two x y) (d:=2^246+2^245+2^242)
    a.data vr (.mem 0 1) (by decide) ?_) (by decide)
  intro m Δ f i t vt tr no
  rw [SetArithmetic.two_map] at no
  refine clash (a.map i) (cut.map i) (carryValid i vp) (carryValid i vr) vt tr
    (carry i other) (g.map i) ?_ no
  intro k Ξ l j q u _ _ vu up _
  have z := comp i j
  have vp' := carryValid z vp
  have yes' := carryMem z yes
  exact pad (Listing.lower (a.data.map z) vp' vu up yes') (by decide)

theorem projectMember (a : World Γ w c J b M) (paid : GroundRules.Ready Γ [descentRule])
    (cut : LowTag.Cut Γ p c J r) (vp : Pf Γ (Force.valid w p) 512) (vr : Pf Γ (Force.valid w r) 512)
    (low : Pf Γ (.mem x J) (2^121)) (other : Pf Γ (.mem y J) (2^121))
    (yes : Pf Γ (memAt w p x y) 96) :
    Pf Γ (memAt w r x y) (2^247) := by
  let Δ := claim w c J x :: HF.Formula.mem x J :: HF.Formula.mem y J :: Γ
  have i : Force.extend id Γ Δ := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ (.tail _ h))
  have t := proofAt a paid x
  have b : Pf Δ (memAt w r x y) (2^246+2^245+2^242+16) :=
    membership (x:=x) (y:=y) (a.map i) (cut.map i) (carryValid i vp) (carryValid i vr)
    (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
    (get (.tail _ (.tail _ List.mem_cons_self))) (carryMem i yes)
  apply (((b.impI.impI.impI.mp other).mp low).mp t).enlarge _ (by decide)
  have u := claimSize w c J x
  have h : depth (memAt w r x y) ≤ 86 := Atoms.Mem.memDepth ..
  simp only [price,depth,Force.K]
  omega

end Descent

open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

/-- Atomic membership of labels only needs the part of a condition
below the window cutoff. -/
theorem Window.reflect (a : Window Γ α B δ K σ c J S)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M) (cut : LowTag.Cut Γ h c J r)
    (vh : Pf Γ (Force.valid (targetSite α) h) 512) (vr : Pf Γ (Force.valid (targetSite α) r) 512)
    (ys : Pf Γ (.mem y S) 512) (xs : Pf Γ (.mem X S) 512)
    (yx : Pf Γ (memAt (targetSite α) h y X) 96)
    (paid : closedAtInput descentRule.sentence ∈ Ω) :
    Pf Γ (memAt (targetSite α) r y X) (2^247) := by
  obtain ⟨area,change⟩ := Common.registered e a.stage.low un.data.high a.stage.order a.stage.below
  have D : Descent.World Γ (targetSite α) c J (α 11) M :=
    ⟨area,change,a.stage.law,Listing.basis e,Union.preorderAt e⟩
  exact Descent.projectMember D (BoundedName.receipt e paid) cut vh vr
    (a.labelLow ys) (a.labelLow xs) yx

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
end
