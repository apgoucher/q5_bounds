import Q5Bounds.Q5.Lower.Frontend.CodeFoundationEquality
import Q5Bounds.Q5.Lower.Frontend.CodeFoundationWitness
import Q5Bounds.Q5.Lower.Frontend.CodeForceAtoms

/-! # Building a membership witness at an arbitrary condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force (Pf K T Site valid edge ap pad get carry carryValid carryEdge)
open Atoms.Mem (link hit found cap cheap foundDepth linkDepth sampleDepth moveLink moveFound moveHit)
open private CodeInduction.Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex)
open Atoms.EqLogic
variable {n m r d e h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z t s b l : Fin n} {f : Fin n → Fin m}
    {σ τ : Fin r → Fin n} {u : HF.Formula r}

theorem putHit (a : Pf Γ (Atoms.EqLogic.active w p z y) d) (b : Pf Γ (eqAt w p x z) e) :
    Pf Γ (hit w p x y) (max d e+36) := by
  have r := activeDepth w p z y
  have t := eqDepth w p x z
  have v : depth (andF (Atoms.EqLogic.active w p z y) (eqAt w p x z)) ≤ 96 := by rw [depth_and]; omega
  have u : depth (hit w p x y) ≤ 100 := by
    have c := activeDepth (w.map Fin.succ) p.succ 0 y.succ
    have b := eqDepth (w.map Fin.succ) p.succ x.succ 0
    rw [hitEq,depth_ex,depth_and]
    omega
  have s := cap u (by decide)
  rw [hitEq] at s ⊢
  apply Deriv.exI z _ s
  rw [CodeInduction.Line.rename_and,renEq]
  exact a.andI b (cap v (by decide))

theorem putFound (v : Pf Γ (valid w s) d) (a : Pf Γ (edge w s q) e)
    (b : Pf Γ (hit w s x y) h) : Pf Γ (found w q x y) (max (max d e + 24) h + 36) := by
  have l := v.andI a (cap (linkDepth w s q) (by decide))
  have s' : depth (andF (link w s q) (hit w s x y)) ≤ 128 := by
    have i := activeDepth (w.map Fin.succ) s.succ 0 y.succ
    have j := eqDepth (w.map Fin.succ) s.succ x.succ 0
    have k := linkDepth w s q
    rw [depth_and,hitEq,depth_ex,depth_and]; omega
  apply Deriv.exI s _ (cap (foundDepth w q x y) (by decide))
  rw [Atoms.Mem.sample,CodeInduction.Line.rename_and,moveLink,moveHit]
  exact l.andI b (cap s' (by decide))
theorem Data.symmetry (a : Data Γ w) (v : Pf Γ (valid w p) 512)
    (e : Pf Γ (eqAt w p x y) 512) : Pf Γ (eqAt w p y x) T := by
  obtain ⟨l,r⟩ := Atoms.EqLogic.split a.expand v e
  exact pad (merge a.expand v (pad r (by decide)) (pad l (by decide))) (by decide)

theorem Data.lowerEq (a : Data Γ w) (vp : Pf Γ (valid w p) 512)
    (vq : Pf Γ (valid w q) 512) (e : Pf Γ (edge w q p) d)
    (b : Pf Γ (eqAt w p x y) h) :
    Pf Γ (eqAt w q x y) (max T (max d h)+4) := by
  have l := (Force.Laws.here a.order).down (r:=2) (.eq 0 1) p q (two x y)
  exact pad (ap (ap (ap (ap l vp) vq) e) b) (by unfold T; omega)

theorem denyFound (i : Force.extend f Γ Δ) (no : Pf Γ ((found w q x y).imp .bot) 512) :
    Pf Δ ((found (w.map f) (f q) (f x) (f y)).imp .bot) 512 := by
  have a := carry i no
  rw [rename,moveFound] at a
  exact a

end Q5Bounds.Frontend.SetProof.Foundation
end
