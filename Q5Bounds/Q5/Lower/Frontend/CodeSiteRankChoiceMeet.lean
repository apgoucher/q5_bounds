import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoiceUnique

/-! # Every family member has a selected point

A denial of the guarded existential would force the actual row X to
be empty. Any member can be read on a refinement as an active child,
where the hit property provides a selected point, contradicting the
denial by uniqueness. Thus the nonempty-members hypothesis rules out
the denial.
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

/-- A prospective member of the family (slot zero) has appeared as
the actual row X. The denial still uses that original slot. -/
structure Against (Γ : List (HF.Formula n)) (w : Site n) (L B p X : Fin n) (σ : Fin 4 → Fin n)
    (d e : Nat) : Prop where
  ctx : State Γ w L (σ 3) (σ 2) B (σ 1) p d
  act : Pf Γ (Atoms.EqLogic.active w p X B) e
  eq : Pf Γ (eqAt w p (σ 0) X) d
  no : Pf Γ (tr w p σ reject) d

variable {e : Nat} {σ : Fin 4 → Fin n}

theorem Against.next (h : Against Γ w L B p X σ d e)
    (i : Force.extend f Γ Δ) (t : Fin m) (vt : Pf Δ (Force.valid (w.map f) t) 512)
    (tp : Pf Δ (Force.edge (w.map f) t (f p)) 512) :
    Against Δ (w.map f) (f L) (f B) t (f X) (f ∘ σ) (d+1000) (e+2^240) := by
  have u := h.ctx.next i t vt tp
  have v := carryValid i h.ctx.vp
  have r := Force.down u.data.order (of_decide_eq_true rfl) (pad v (by decide))
    (pad vt (by decide)) (pad tp (by decide)) (carryTr i h.no)
  have a := h.ctx.high
  have b : depth reject ≤ 50 := by decide
  exact ⟨u,lowerActive u.ord v vt tp (carryActive i h.act),
    pad (u.data.lowerEq v vt tp (carryEq i h.eq)) (by unfold T at *;omega),
    pad r (by omega)⟩

private theorem Against.hit (h : Against Γ w L B p X σ d e)
    (sm : d ≤ 2^245+24000) (cap : e ≤ T)
    (tx : Pf Γ (memAt w p t X) 512) : Pf Γ .bot (2^250+23000) := by
  have self := Force.self h.ctx.data.order (pad h.ctx.vp (by decide))
  refine pad (Foundation.witness (k:=2^250+22000) tx (pad h.ctx.vp (by decide)) self ?_) (by decide)
  intro m Δ f i q r vq qp rx _
  have b := h.next i q vq qp
  refine h.ctx.rows.hit i q (f X) r vq (pad b.act (by unfold T at cap;omega)) rx
    (d:=2^249+22000) ?_
  intro l Θ g j s y vs sq low mem act
  have a := b.next j s vs sq
  have pick : Chosen Θ ((w.map f).map g) (g (f L)) (g (f (σ 3))) (g (f (σ 2))) (g (f B))
      (g (f (σ 1))) s (g (f (σ 0))) (g (f X)) y (d+1000+1000) (2^246) :=
    ⟨a.ctx,pad a.act (by unfold T at cap;omega),pad a.eq (by omega),mem,pad act (by decide),by decide⟩
  exact pick.contradiction (g ∘ f ∘ σ) (by omega) (by decide) low (pad a.no (by omega))

def absent : HF.Formula 3 := .all (.imp (.mem 0 3) (N (.mem 0 1)))

private theorem Against.absent (h : Against Γ w L B p X σ d 512)
    (sm : d ≤ 2^245+20000) :
    Pf Γ (tr w p (three X (σ 2) (σ 3)) absent) (2^250+23100) := by
  unfold Transversal.absent
  refine pad (forallI (d:=2^250+23094) (by decide) ?_) (by decide)
  intro m Δ f i t _
  refine belowI (d:=2^250+23084) (by decide) ?_
  intro k Ξ g j q vq qp _
  have b := h.next (comp i j) q vq qp
  refine belowI (a:=.mem 0 1) (b:=.bot) (d:=2^250+23074) (by decide) ?_
  intro l Θ u e r vr rq tx
  rw [atomicAt] at tx
  exact pad ((b.next e r vr rq).hit (t:=u (g t)) (by omega) (by decide) tx) (by decide)

/-- The denial forces the literal member X to be empty. It is a member
of B, hence by equality also a member of A, contradicting fullness. -/
theorem Against.contradiction (h : Against Γ w L B p X σ d 512)
    (sm : d ≤ 2^245+20000) : Pf Γ .bot (2^250+23200) := by
  have a := h.ctx
  have i := Force.sameContext Γ
  have low : Inside Γ w L X (2^243) := a.live.child i p X h.act
  have live : Pf Γ (memAt w p X (σ 3)) (2^247) := a.live.live i p X a.vp low
  have xb := childMember a.data a.vp h.act
  have xa := Decide.transport a.data a.vp (ap (a.data.here.refl p X) a.vp)
    (opposite a.data a.vp (pad a.eq sm)) xb
  have ne := pad a.ne sm
  unfold full at ne
  have l := Force.allE (of_decide_eq_true rfl) ne low.live
  have t := useAt a.data a.vp l (by decide) live
  have ex := useAt a.data a.vp t (by decide) xa
  have no := h.absent sm
  have self := Force.self a.data.order (pad a.vp (by decide))
  exact pad (Force.mp (σ:=three X (σ 2) (σ 3)) (a:=Transversal.absent) (b:=.bot) (e:=2^250+23100)
    (of_decide_eq_true rfl) ex (pad a.vp (by decide)) (pad self (by decide)) no) (by decide)

/-- Open X ∈ B once and use that actual representative through the
whole existence argument, including the eventual uniqueness test. -/
theorem refute (h : State Γ w L (σ 3) (σ 2) B (σ 1) p d)
    (sm : d ≤ 2^245+15000)
    (xa : Pf Γ (memAt w p (σ 0) (σ 2)) (T+4))
    (no : Pf Γ (tr w p σ reject) 512) :
    Pf Γ .bot (2^250+23400) := by
  have xb := Decide.transport h.data h.vp (ap (h.data.here.refl p (σ 0)) h.vp)
    (pad h.eq sm) xa
  have self := Force.self h.data.order (pad h.vp (by decide))
  refine pad (Foundation.witness (k:=2^250+23200) xb (pad h.vp (by decide)) self ?_) (by decide)
  intro m Δ f i t X vt tp act eq
  have a := h.next i t vt tp
  have denial := Force.down a.data.order (of_decide_eq_true rfl)
    (pad (carryValid i h.vp) (by decide)) (pad vt (by decide)) (pad tp (by decide)) (carryTr i no)
  have high := h.high
  have small : depth reject ≤ 50 := by decide
  have b : Against Δ (w.map f) (f L) (f B) t X (f ∘ σ) (d+1000) 512 :=
    ⟨a,act,pad eq (by omega),pad denial (by unfold T at *;omega)⟩
  exact b.contradiction (by omega)

end Transversal

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
