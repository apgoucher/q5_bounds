import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoiceSpec

/-! # The hypotheses at a common condition

A and B need only be forced equal. All family assumptions about A descend
to any refinement. At the time we compare two selector entries, transport
the two memberships in B back to A, then specialize disjointness there.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Q5Bounds.Q5.Lower.Frontend.CodeRegion

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

open Foundation (carryMem)
open Atoms.EqLogic (carryActive)
open Force (carryTr)
open private atomicAt targetMap from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private lower basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

namespace Transversal
variable {A B C X Y Z : Fin n}

/-- Two consequences of the retained listing. -/
structure Access (Γ : List (HF.Formula n)) (w : Site n) (L U B : Fin n) : Prop where
  live : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x, Pf Δ (Force.valid (w.map f) p) 512 → Inside Δ (w.map f) (f L) x (2^243) →
      Pf Δ (memAt (w.map f) p x (f U)) (2^247)
  child : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p x, Pf Δ (Atoms.EqLogic.active (w.map f) p x (f B)) 512 → Inside Δ (w.map f) (f L) x (2^243)

theorem Access.map (a : Access Γ w L U B) (i : Force.extend f Γ Δ) :
    Access Δ (w.map f) (f L) (f U) (f B) :=
  ⟨fun j => a.live (comp i j),fun j => a.child (comp i j)⟩

theorem accessOf (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M) (a : Inside Γ (targetSite α) (α 12) B (57+2^120)) :
    Access Γ (targetSite α) (α 12) U B := by
  constructor
  · intro m Δ f i p x v k
    exact pad ((u.map i).force (comp e i) k v) (by decide)
  · intro m Δ f i p x j
    have k := (a.map i).child (u.map i).data j
    exact ⟨pad k.low (by decide),pad k.live (by decide)⟩

theorem lowerActive (o : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vt : Pf Γ (Force.valid w t) 512)
    (e : Pf Γ (Force.edge w t p) 512)
    (h : Pf Γ (Atoms.EqLogic.active w p x y) d) :
    Pf Γ (Atoms.EqLogic.active w t x y) (d+2^240) := by
  have i := Force.addContext Γ (Atoms.EqLogic.active w p x y)
  have r := Force.active_down (x:=x) (y:=y) (o.map i) (carryValid i vp)
    (carryValid i vt) (pad (carryEdge i e) (by decide)) (get List.mem_cons_self)
  exact r.inlineProof h

structure State (Γ : List (HF.Formula n)) (w : Site n) (L U A B C p : Fin n) (d : Nat) : Prop where
  data : Foundation.Data Γ w
  ord : Force.Preorder Γ w
  live : Access Γ w L U B
  rows : Picks Γ w L B C
  vp : Pf Γ (Force.valid w p) 512
  eq : Pf Γ (eqAt w p A B) d
  ne : Pf Γ (tr w p (two A U) full) d
  sep : Pf Γ (tr w p (two A U) dis) d
  high : T ≤ d

theorem State.map (h : State Γ w L U A B C p d) (i : Force.extend f Γ Δ) :
    State Δ (w.map f) (f L) (f U) (f A) (f B) (f C) (f p) d := by
  have n := carryTr i h.ne
  have s := carryTr i h.sep
  rw [SetArithmetic.two_map] at n s
  exact ⟨h.data.map i,h.ord.map i,h.live.map i,h.rows.map i,carryValid i h.vp,
    carryEq i h.eq,n,s,h.high⟩

theorem State.next (h : State Γ w L U A B C p d) (i : Force.extend f Γ Δ)
    (t : Fin m) (vt : Pf Δ (Force.valid (w.map f) t) 512)
    (e : Pf Δ (Force.edge (w.map f) t (f p)) 512) :
    State Δ (w.map f) (f L) (f U) (f A) (f B) (f C) t (d+1000) := by
  have u := h.map i
  have eq := u.data.lowerEq u.vp vt e u.eq
  have n := Force.down u.data.order (of_decide_eq_true rfl) (pad u.vp (by decide))
    (pad vt (by decide)) (pad e (by decide)) u.ne
  have s := Force.down u.data.order (of_decide_eq_true rfl) (pad u.vp (by decide))
    (pad vt (by decide)) (pad e (by decide)) u.sep
  have a := h.high
  have b : depth full ≤ 50 := by decide
  have c : depth dis ≤ 50 := by decide
  exact ⟨u.data,u.ord,u.live,u.rows,vt,pad eq (by unfold T at *; omega),
    pad n (by omega),pad s (by omega),by omega⟩

theorem opposite (a : Foundation.Data Γ w) (v : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (eqAt w p x y) d) : Pf Γ (eqAt w p y x) (d+T) := by
  have i := Force.addContext Γ (eqAt w p x y)
  have s := (a.map i).symmetry (x:=x) (y:=y) (carryValid i v) (get List.mem_cons_self)
  exact s.inlineProof h

/-- Application at the current condition, for a membership antecedent. -/
theorem useAt {l h' : Nat} {σ : Fin l → Fin n} {P : HF.Formula l} {i j : Fin l}
    (a : Foundation.Data Γ w) (v : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (tr w p σ (.imp (.mem i j) P)) d) (sm : depth P ≤ 1000)
    (b : Pf Γ (memAt w p (σ i) (σ j)) h') :
    Pf Γ (tr w p σ P) (max d (max (T+1) h')+5) := by
  have l := Force.self a.order (pad v (by decide))
  exact Force.mp (by simp only [depth]; unfold Force.B; omega) h
    (pad v (by unfold T; omega)) (pad l (by omega)) (pad b (by omega))

theorem State.separate (h : State Γ w L U A B C p d) (sm : d ≤ 2^246) :
    Separate Γ w L B p := by
  intro m Δ f i x y z nx ny nz xb yb zx zy
  have r := h.map i
  have eq := opposite r.data r.vp (pad r.eq sm)
  have xa := Decide.transport r.data r.vp (ap (r.data.here.refl _ x) r.vp) eq xb
  have ya := Decide.transport r.data r.vp (ap (r.data.here.refl _ y) r.vp) eq yb
  have g := pad r.sep sm
  unfold dis at g
  have x0 := Force.allE (of_decide_eq_true rfl) g nx.live
  have x1 := useAt r.data r.vp x0 (by decide) (h.live.live i _ _ r.vp nx)
  have x2 := useAt r.data r.vp x1 (by decide) xa
  have y0 := Force.allE (of_decide_eq_true rfl) x2 ny.live
  have y1 := useAt r.data r.vp y0 (by decide) (h.live.live i _ _ r.vp ny)
  have y2 := useAt r.data r.vp y1 (by decide) ya
  have z0 := Force.allE (of_decide_eq_true rfl) y2 nz.live
  have z1 := useAt r.data r.vp z0 (by decide) (h.live.live i _ _ r.vp nz)
  have z2 := useAt r.data r.vp z1 (by decide) zx
  have z3 := useAt r.data r.vp z2 (by decide) zy
  exact pad z3 (by decide)

end Transversal

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
