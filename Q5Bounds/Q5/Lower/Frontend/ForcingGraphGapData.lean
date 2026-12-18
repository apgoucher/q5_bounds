import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapOne
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapApply

/-! # The two regions used for both stage reflections
The graph has domain R. It carries W to R, and every stage in W
is below the critical image l. Both reflections use this same bound.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit
open Force (Pf K get ap pad extend carry)
open Measure.Pinned (registered binary image ready emptyTail emptyProof renBinary bothWays)
open Source.Forcing.Realize (dcStage)
open Source.Forcing.Realize.Critical (stageDepth)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E x y z u v w κ l W R L : Fin n}
  {P : HF.Formula 1} {p q : HF.Formula n}

open Premise (atIndex)

/-- The graph's domain is exactly R. -/
def total (E R : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 R.succ) (image E.succ 0))
def covered (E R : Fin n) : HF.Formula n :=
  .all (.imp (image E.succ 0) (.mem 0 R.succ))
def bound (W l : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 W.succ) (.imp (atIndex dcStage 0) (.mem 0 l.succ)))

structure Area (Γ : List (HF.Formula n)) (E W R l : Fin n) : Prop where
  domain : Pf Γ (total E R) 0
  inside : Pf Γ (covered E R) 0
  cut : Pf Γ (bound W l) 0
  left : Pf Γ (entry E W R) 0
  lower : Pf Γ (atIndex Premise.downward E) 0
  send : Pf Γ (registered E (.move dcStage)) 0
  pass : Pf Γ (registered E (.move (boundedStage dcStage))) 0
  reflect : Pf Γ (registered E (.reflect (stageAbove dcStage))) 0
  relate : Pf Γ (registered E (.move (.mem 0 1 : HF.Formula 2))) 0

theorem renLaw (c : Clause) (i : Force.extend f Γ Δ) (h : Pf Γ (registered E c) d) :
    Pf Δ (registered (f E) c) d := by
  have u := carry i h
  rw [registered,Line.rename_comp] at u
  exact u

theorem Area.map (s : Area Γ E W R l) (i : Force.extend f Γ Δ) :
    Area Δ (f E) (f W) (f R) (f l) := by
  have t := carry i s.cut
  simp only [bound,rename,renIndex] at t
  have y := carry i s.lower
  rw [renIndex] at y
  exact ⟨carry i s.domain,carry i s.inside,t,carry i s.left,y,
    renLaw _ i s.send,renLaw _ i s.pass,renLaw _ i s.reflect,renLaw _ i s.relate⟩

theorem Area.below (s : Area Γ E W R l) (hx : Pf Γ (.mem x W) d)
    (px : Pf Γ (atIndex dcStage x) h) : Pf Γ (.mem x l) (max d h+4) := by
  have z : depth (bound W l) ≤ 600 := by
    have sz := stageDepth
    simp only [bound,depth,atIndex,depth_rename]
    omega
  have j := s.cut.allE x
  unfold bound at z
  have w := j.enlarge (max_le le_rfl (capGap (z.trans (by decide)))) le_rfl
  simp only [rename,renIndex] at w
  have a : Pf Γ ((HF.Formula.mem x W).imp ((atIndex dcStage x).imp (.mem x l))) 2 := w
  exact pad (ap (ap a hx) px) (by omega)

theorem Area.call (s : Area Γ E W R l) (hx : Pf Γ (.mem x R) d) :
    Pf Γ (image E x) (d+3) :=
  pad (ap (u:=.mem x R) (v:=image E x)
    ((s.domain.allE x).enlarge (of_decide_eq_true rfl) le_rfl) hx) (by omega)

theorem Area.back (s : Area Γ E W R l) (q : Pf Γ (image E x) d) :
    Pf Γ (.mem x R) (d+3) :=
  pad (ap (u:=image E x) (v:=.mem x R)
    ((s.inside.allE x).enlarge (of_decide_eq_true rfl) le_rfl) q) (by omega)

theorem Area.domainLeft (s : Area Γ E W R l) (hx : Pf Γ (.mem x W) d) :
    Pf Γ (image E x) (d+8) := by
  have a := s.lower
  rw [atIndex,Premise.downward] at a
  have b := a.specialise W (of_decide_eq_true rfl)
  have c := b.specialise R (of_decide_eq_true rfl)
  have t : Pf Γ ((entry E W R).imp (.all (.imp (.mem 0 W.succ) (image E.succ 0)))) 4 := c
  have k : Pf Γ ((HF.Formula.mem x W).imp (image E x)) 7 :=
    ((ap t s.left).allE x).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap k hx) (by omega)

theorem Area.moveMem (s : Area Γ E W R l) (xy : Pf Γ (entry E x y) d)
    (uv : Pf Γ (entry E u v) h) (xu : Pf Γ (.mem x u) k) :
    Pf Γ (.mem y v) (max (max d h) k + 128) := by
  have t := applyTwo (P:=.mem 0 1) (by decide) s.relate
    (pad xy (le_max_left d h)) (pad uv (le_max_right d h))
  have i : Pf Γ ((HF.Formula.mem x u).imp (.mem y v)) (max 0 (max d h) + 100 + 24) :=
    t.left (of_decide_eq_true rfl)
  exact pad (ap i xu) (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
