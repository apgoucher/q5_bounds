import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoiceState

/-! # Uniqueness against an arbitrary forced member

The chosen point is active in the selector, while the competitor is
only forced to be a member. Open its membership on a refinement, use
the resulting active row for comparison, and return to the original
name by transitivity. Atomic regularity then gives forced equality.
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

variable {e : Nat}

structure Chosen (Γ : List (HF.Formula n)) (w : Site n) (L U A B C p x X y : Fin n) (d e : Nat) :
    Prop where
  ctx : State Γ w L U A B C p d
  act : Pf Γ (Atoms.EqLogic.active w p X B) e
  eq : Pf Γ (eqAt w p x X) e
  mem : Pf Γ (memAt w p y X) e
  pick : Pf Γ (Atoms.EqLogic.active w p y C) e
  high : T ≤ e

theorem Chosen.next (h : Chosen Γ w L U A B C p x X y d e)
    (i : Force.extend f Γ Δ) (t : Fin m) (vt : Pf Δ (Force.valid (w.map f) t) 512)
    (l : Pf Δ (Force.edge (w.map f) t (f p)) 512) :
    Chosen Δ (w.map f) (f L) (f U) (f A) (f B) (f C) t (f x) (f X) (f y)
      (d+1000) (e+2^241) := by
  have k := h.ctx.next i t vt l
  have a := h.high
  have u := carryValid i h.ctx.vp
  exact ⟨k,pad (lowerActive k.ord u vt l (carryActive i h.act)) (by omega),
    pad (k.data.lowerEq u vt l (carryEq i h.eq)) (by unfold T at *;omega),
    pad (lower k.data u vt l (carryMem i h.mem)) (by unfold T at *;omega),
    pad (lowerActive k.ord u vt l (carryActive i h.pick)) (by omega),by omega⟩

theorem Chosen.equal (h : Chosen Γ w L U A B C p x X y d e)
    (sm : d ≤ 2^245+40000) (cap : e ≤ 2^246+2^245)
    (zx : Pf Γ (memAt w p z x) (T+4)) (zc : Pf Γ (memAt w p z C) 512) :
    Pf Γ (eqAt w p z y) (2^249+400) := by
  refine pad (Decide.regular (σ:=two z y) (d:=2^249+300) h.ctx.data h.ctx.vp
    (.eq 0 1) (by decide) ?_) (by decide)
  intro m Δ f i t vt tp no
  rw [SetArithmetic.two_map] at no
  have h' := h.next i t vt tp
  have a := lower h'.ctx.data (carryValid i h.ctx.vp) vt tp (carryMem i zx)
  refine pad (Foundation.witness (k:=2^249+100) (carryMem i zc) vt tp ?_) (by decide)
  intro k Θ g j s r vs st rc zr
  have b := h'.next j s vs st
  have l := b.ctx
  have zX := lower l.data (carryValid j vt) vs st (carryMem j a)
  have rr := Decide.transport l.data vs zr b.eq zX
  have u := Force.sameContext Θ
  have ry : Pf Θ (eqAt ((w.map f).map g) s r (g (f y))) (2^249) :=
    l.rows.compare u s (g (f X)) (g (f y)) r vs (l.separate (by omega)) (pad b.act (by omega))
      (pad b.mem (by omega)) (pad b.pick (by omega)) (pad rr (by unfold T;omega)) rc
  have eq := ap (ap (ap (l.data.here.trans s (g (f z)) r (g (f y))) vs) zr) ry
  exact pad (denyEq vs st (carryNotEq (x:=f z) (y:=f y) j no) eq) (by decide)

theorem Chosen.alone (σ : Fin 5 → Fin n)
    (h : Chosen Γ w L U A B (σ 2) p (σ 1) X (σ 0) d e)
    (sm : d ≤ 2^245+30000) (cap : e ≤ 2^246+2^242) :
    Pf Γ (tr w p σ alone) (2^249+500) := by
  unfold Transversal.alone
  refine pad (forallI (d:=2^249+490) (by decide) ?_) (by decide)
  intro m Δ f i z _
  refine belowI (d:=2^249+480) (by decide) ?_
  intro l Ξ g j q vq qp _
  have b := h.next (comp i j) q vq qp
  refine belowI (d:=2^249+470) (by decide) ?_
  intro r Θ k a s vs sq zx
  rw [atomicAt] at zx
  have c := b.next a s vs sq
  refine belowI (d:=2^249+460) (by decide) ?_
  intro t Ω u e' v vv vs' zc
  rw [atomicAt] at zc
  have o := c.next e' v vv vs'
  have zz := lower o.ctx.data (carryValid e' vs) vv vs' (carryMem e' zx)
  exact pad (o.equal (z:=u (k (g z))) (by omega) (by omega)
    (pad zz (by unfold T;omega)) zc) (by decide)

def reject : HF.Formula 4 := .all (.imp (.mem 0 4) (N point))

theorem Chosen.result (σ : Fin 5 → Fin n)
    (h : Chosen Γ w L U A B (σ 2) p (σ 1) X (σ 0) d e)
    (sm : d ≤ 2^245+30000) (cap : e ≤ 2^246+2^242) :
    Pf Γ (tr w p σ point) (2^249+21000) := by
  have I := h.ctx.data
  have vp := h.ctx.vp
  have l := Decide.transport I vp (ap (I.here.refl p (σ 0)) vp) (opposite I vp h.eq) h.mem
  have r := childMember I vp h.pick
  have both := Decide.both (σ:=σ) (a:=.mem 0 2) (b:=Transversal.alone) (d:=2^249+500)
    I.order vp (by decide) (by decide) (pad r (by unfold T;omega)) (h.alone σ sm cap)
  exact pad (Decide.both (d:=max (2^249+500) T + 9100) (σ:=σ) (a:=.mem 0 1) (b:=andF (.mem 0 2) Transversal.alone)
    I.order vp (by decide) (by decide) (pad l (by unfold T;omega)) both) (by decide)

theorem Chosen.contradiction (σ : Fin 4 → Fin n)
    (h : Chosen Γ w L (σ 3) A B (σ 1) p (σ 0) X y d e)
    (sm : d ≤ 2^245+30000) (cap : e ≤ 2^246+2^242)
    (ny : Inside Γ w L y (2^243))
    (no : Pf Γ (tr w p σ reject) (2^246)) :
    Pf Γ .bot (2^249+22000) := by
  have m : Pf Γ (memAt w p y (σ 3)) (2^247) :=
    h.ctx.live.live (Force.sameContext Γ) p y h.ctx.vp ny
  unfold reject at no
  have t := Force.allE (of_decide_eq_true rfl) no ny.live
  have u := useAt h.ctx.data h.ctx.vp t (by decide) m
  have s := Force.self h.ctx.data.order (pad h.ctx.vp (by decide))
  have ans := h.result (Fin.cases y σ) sm cap
  exact pad (Force.mp (a:=point) (b:=.bot) (of_decide_eq_true rfl) u
    (pad h.ctx.vp (by decide)) (pad s (by decide)) ans) (by decide)

end Transversal

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
