import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapReflect

/-! # Repeated use of the same stage reflection
A reflected stage arrives with its position in W and hence with an
image. This is enough to feed the very same construction again.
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

structure Fixed (Γ : List (HF.Formula n)) (E W R l t : Fin n) : Prop extends Area Γ E W R l where
  arrow : Pf Γ (entry E l t) 0
  atL : Pf Γ (atIndex dcStage l) 128

variable {t : Fin n}

theorem Fixed.map (s : Fixed Γ E W R l t) (i : Force.extend f Γ Δ) :
    Fixed Δ (f E) (f W) (f R) (f l) (f t) := by
  have t := carry i s.atL
  rw [renIndex] at t
  exact ⟨s.toArea.map i,carry i s.arrow,t⟩

/-- One whole reflected existential. -/
theorem Fixed.next (s : Fixed Γ E W R l t) (xy : Pf Γ (entry E x y) 0)
    (xw : Pf Γ (.mem x W) 128) (px : Pf Γ (atIndex dcStage x) 128) :
    Pf Γ (ex (between x.succ 0 W.succ)) 700 := by
  have pt := applyOne (stageDepth.trans (by decide)) s.send s.arrow s.atL
  have yt := s.moveMem xy s.arrow (s.below xw px)
  have inside := s.moveMem xy s.left xw
  have high := s.over (s.call inside) yt pt
  exact pad (s.backAcross xy high) (by decide)

theorem openImage (a : Pf Γ (image E x) d) (sz : depth p ≤ 750)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y, Pf Δ (entry (f E) (f x) y) 0 → Pf Δ (rename f p) h) :
    Pf Γ p (max d h+48) := by
  apply a.exE _ (of_decide_eq_true rfl) (fitsGap (sz.trans (by decide)))
  exact body (f:=Fin.succ) (fun _ i => .tail _ (List.mem_map_of_mem i)) 0 (get (.head _))

theorem openStage (a : Pf Γ (ex (between x.succ 0 W.succ)) d) (sz : depth p ≤ 750)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Pf Δ (.mem z (f W)) 128 → Pf Δ (.mem (f x) z) 128 →
      Pf Δ (atIndex dcStage z) 128 → Pf Δ (rename f p) h) :
    Pf Γ p (max d h+48) := by
  let q := between x.succ 0 W.succ
  let Ω := q :: Γ.map (rename Fin.succ)
  have v : Pf Ω q 0 := get (.head _)
  have small : depth q ≤ 600 := betweenDepth ..
  apply a.exE _ (fitsGap (by rw [depth_ex]; change depth q + 3 ≤ _; omega))
    (fitsGap (sz.trans (by decide)))
  unfold q between at v small
  have cost := capGap (small.trans (by decide))
  have next := v.right cost
  rw [depth_and] at small
  exact body (f:=Fin.succ) (fun _ i => .tail _ (List.mem_map_of_mem i)) 0
    (pad (v.left cost) (by decide)) (pad (next.left (capGap (by omega))) (by decide))
    (pad (next.right (capGap (by omega))) (by decide))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
