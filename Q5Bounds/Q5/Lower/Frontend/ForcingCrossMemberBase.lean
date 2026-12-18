import Q5Bounds.Q5.Lower.Frontend.ForcingCrossTag
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedCut
import Q5Bounds.Q5.Lower.Frontend.CodeForceHit

/-! # Conditions, cuts and the induction hypothesis for one member comparison -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry comp T)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire relationF dep_relation
  edgeF carrierF dep_edge dep_set)
open Prepared.Bearing.HeadSite
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}
variable {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}
open private shortCut from Q5Bounds.Q5.Lower.Frontend.ForcingJointUnion
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Atoms.Mem (found link moveFound)
open Force (N Site)
open Measure.Pinned (sourceSite targetSite)
open GraphKit.NameTests (nameSet)
attribute [local irreducible] Force.tr Atoms.EqLogic.active
variable {A : Site n} {p q : Fin n}

namespace Literal

structure Scope (Γ : List (HF.Formula n)) (Ω : List (HF.Formula 1))
    (α : Fin 19 → Fin n) (R S y : Fin n) : Prop where
  introHead : Force.extend α (head Ω) Γ
  col : Atoms.Equation.Instances Ω
  car : Pf Γ (Order.describes carrierF (α 3) (α 9)) 0
  desc : Pf Γ (Order.describes edgeF R (α 9)) 0
  names : Pf Γ (rename (two S (α 9)) nameSet) (T+48)
  ny : Pf Γ (.mem y S) T

theorem Scope.map (a : Scope Γ Ω α R S y) (j : Force.extend f Γ Δ) :
    Scope Δ Ω (f ∘ α) (f R) (f S) (f y) := by
  have r := carry j a.car
  have s := carry j a.desc
  have h := carry j a.names
  rw [Order.describes,Line.rename_comp,SetArithmetic.two_map] at r s
  rw [Line.rename_comp,SetArithmetic.two_map] at h
  exact ⟨comp a.introHead j,a.col,r,s,h,carry j a.ny⟩

structure Point (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (p c : Fin n) : Prop where
  live : Pf Γ (.mem p (α 14)) T
  cut : Pf Γ (cutF p (α 9) c) 24

theorem Point.map (h : Point Γ α p c) (j : Force.extend f Γ Δ) :
    Point Δ (f ∘ α) (f p) (f c) :=
  ⟨carry j h.live,((Hit.mk h.cut (small (dep_cut ..))).shiftCut j).pf⟩

/-- The equality comparison is needed only on the children occurring
in a membership hit, in the order in which the hit was found. -/
structure Children (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (R S x y : Fin n) : Prop where
  down : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p c z, Point Δ (f ∘ α) p c →
    Pf Δ (Atoms.EqLogic.active (targetSite (f ∘ α)) p z (f y)) T →
    Pf Δ (eqAt (targetSite (f ∘ α)) p (f x) z) T →
    Pf Δ (eqAt (sourceSite (f ∘ α) (f R) (f S)) c (f x) z) (2*T+512)
  up : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p c z, Point Δ (f ∘ α) p c →
    Pf Δ (Atoms.EqLogic.active (sourceSite (f ∘ α) (f R) (f S)) c z (f y)) T →
    Pf Δ (eqAt (sourceSite (f ∘ α) (f R) (f S)) c (f x) z) T →
    Pf Δ (eqAt (targetSite (f ∘ α)) p (f x) z) (2*T+512)

theorem Children.map (h : Children Γ α R S x y) (i : Force.extend f Γ Δ) :
    Children Δ (f ∘ α) (f R) (f S) (f x) (f y) := by
  constructor
  · intro k Ξ g j p c z t a e
    exact h.down (comp i j) p c z t a e
  · intro k Ξ g j p c z t a e
    exact h.up (comp i j) p c z t a e

open private readUpper validLower throughMiddle writeEdge
  from Q5Bounds.Q5.Lower.Frontend.ForcingCrossEdge
open private readFinal from Q5Bounds.Q5.Lower.Frontend.ForcingJointUnion

/-- Lower through a two-edge chain, keeping only early validity of its target. -/
theorem Scope.through (a : Scope Γ Ω α R S y) (k : Point Γ α q c)
    (vr : Pf Γ (.mem r (α 14)) T) (vd : Pf Γ (.mem u (α 3)) T)
    (qr : Pf Γ (entry (α 15) q r) T) (rd : Pf Γ (entry (α 15) r u) T) :
    Pf Γ (entry R c u) (2*T) := by
  have i := a.introHead
  have qu := throughMiddle (x:=r) (z:=q) (c:=u) i
    (readUpper i qr) (readFinal i vr) (pad (readUpper i rd) (by decide))
  have cu := ap ((atCarriers i k.live vd c).right.ap k.cut).left.pf qu
  exact writeEdge i (pad a.desc (by decide)) (pad cu (by decide)) (pad (validLower i vd) (by decide))

theorem Scope.withCut (a : Scope Γ Ω α R S y) (vp : Pf Γ (.mem p (α 14)) T)
    (k : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c, Point Δ (f ∘ α) (f p) c → Pf Δ .bot d) :
    Pf Γ .bot (max (T+48+2^220) d+48) := by
  let P := cutF p.succ (α 9).succ 0
  have j := added P Γ
  have h := cutAt a.introHead vp
  have z := k j 0 ⟨carry j vp,get List.mem_cons_self⟩
  have sz : depth (ex P) ≤ 430 := by
    rw [depth_ex]
    exact (Nat.add_le_add_right (dep_cut ..) _).trans (by decide)
  exact h.exE (q:=.bot) z (room sz) (of_decide_eq_true rfl)

theorem Scope.withJoint (a : Scope Γ Ω α R S y) (l : Point Γ α p c)
    (uc : Pf Γ (entry R u c) T)
    (k : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r, Pf Δ (.mem r (f (α 14))) T → Pf Δ (entry (f (α 15)) r (f p)) T →
        Pf Δ (entry (f (α 15)) r (f u)) T → Pf Δ .bot d) :
    Pf Γ .bot (max (2*T+210) d+48) := by
  let P := Measure.Pinned.together ((targetSite α).map Fin.succ) 0 p.succ u.succ
  have j := added P Γ
  have h : Hit Γ (ex P) (2*T+210) :=
    ⟨jointOfEdge a.introHead (pad a.desc (by decide)) l.live l.cut uc,of_decide_eq_true rfl⟩
  have z := k j 0 (pad h.opened.left.pf (by decide))
    (pad h.opened.right.left.pf (by decide)) (pad h.opened.right.right.pf (by decide))
  exact h.elim (p:=.bot) (done z) (of_decide_eq_true rfl)

theorem memberByRefutation (w : Site n) (q x y : Fin n)
    (k : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ d, Pf Δ (Force.valid (w.map f) d) T → Pf Δ (Force.edge (w.map f) d (f q)) T →
      Pf Δ (N (found (w.map f) d (f x) (f y))) 0 → Pf Δ .bot e) :
    Pf Γ (memAt w q x y) (e+16) := by
  let P := link (w.map Fin.succ) 0 q.succ
  let X := found (w.map Fin.succ) 0 x.succ y.succ
  let Δ := P :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ (N X :: Δ) := fun _ h =>
    .tail _ (.tail _ (List.mem_map_of_mem h))
  have l : Hit (N X :: Δ) P 0 :=
    ⟨get (.tail _ List.mem_cons_self),small (Atoms.Mem.linkDepth ..)⟩
  have z := k j 0 (pad l.left.pf (by decide)) (pad l.right.pf (by decide))
    (get List.mem_cons_self)
  have b : Pf Δ X (e+10) := by
    have v : depth X ≤ 260 := Atoms.Mem.foundDepth ..
    apply z.impI.classical.enlarge _ le_rfl
    simp only [price,depth,K]
    omega
  exact Atoms.Mem.introMem b

theorem denyFound (no : Pf Γ (N (found A p x y)) 0)
    (live : Pf Γ (Force.valid A q) (2*T)) (l : Pf Γ (Force.edge A q p) (2*T))
    (a : Pf Γ (Atoms.EqLogic.active A q z y) (2*T+221))
    (eq : Pf Γ (eqAt A q x z) (2*T+512)) : Pf Γ .bot (2*T+585) :=
  ap no (Foundation.putFound live l (Foundation.putHit a eq))

end Literal
end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
