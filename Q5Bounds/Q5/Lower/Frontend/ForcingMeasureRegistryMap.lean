import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRegistryUnique

/-! # The image of a set determined by a registered formula

Reflect at the early height to obtain an object in the domain of the
graph, transfer its set equation, then identify both endpoints by
Extensionality. The two local object witnesses are discharged here.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_ex depth_and depth_rename)
open SetArithmetic (rename)
open Prepared.Bearing
open Force (Site Laws Pf K T B tr N valid edge named extend carry carryTr carryValid carryEdge)

variable {n m r h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E F : Site n} {e p q c d t y : Fin n}
  {a : HF.Formula r} {σ τ : Fin r → Fin n}

open CodeInduction
open GraphKit
open Source.Forcing.Realize (tests)
open SetArithmetic (two three)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {P : HF.Formula 2} {x z u v b j : Fin n}

structure Definition (P : HF.Formula 2) : Prop where
  reflect : Clause.reflect (Orders.setF P) ∈ tests.clauses
  send : Clause.move (Orders.setF P) ∈ tests.clauses
  small : depth P ≤ 470
  size : depth (Orders.setF P) ≤ 470

private theorem identify (g : Registry Γ e) (A : Equality Γ) (D : Definition P)
    (large : 560 ≤ h) (uv : Pf Γ (entry e u v) h)
    (a : Pf Γ (binary (Orders.setF P) z u) h)
    (b : Pf Γ (binary (Orders.setF P) j v) h)
    (x0 : Pf Γ (binary (Orders.setF P) x u) 24) (xy : Pf Γ (entry e x y) 0) :
    Pf Γ (entry e z j) (h+491) := by
  have t : Pf Γ (binary (Orders.setF P) y v) (h+74) :=
    Force.pad (g.send D.send D.size (Force.pad xy (Nat.zero_le h)) uv
      (Force.pad x0 (by omega))) (by omega)
  have left := A.unique D.small (Force.pad x0 (show 24 ≤ h+74 by omega))
    (Force.pad a (by omega))
  have right := A.unique D.small t (Force.pad b (by omega))
  exact A.rewriteEntry left right xy

theorem Registry.maps (g : Registry Γ e) (A : Equality Γ) (D : Definition P)
    (large : 560 ≤ h) (uv : Pf Γ (entry e u v) h)
    (a : Pf Γ (binary (Orders.setF P) z u) h)
    (b : Pf Γ (binary (Orders.setF P) j v) h) :
    Pf Γ (entry e z j) (h+587) := by
  let Q := Orders.setF P
  have found := g.obtainSource D.reflect D.size uv a
  let w := ready Q e.succ 0 u.succ
  let Δ := w :: Γ.map (rename Fin.succ)
  let Θ := entry e.succ.succ 1 0 :: Δ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ m => .tail _ (List.mem_map_of_mem m)
  have l : Force.extend Fin.succ Δ Θ := fun _ m => .tail _ (List.mem_map_of_mem m)
  have il := Force.comp i l
  have x : Pf Δ w 0 := Force.get List.mem_cons_self
  have d : depth (image e.succ 0) = 27 := rfl
  have sm : depth Q ≤ 470 := D.size
  have cost : price w + 64 ≤ K := by
    simp only [w,ready,price,K,depth_and,d,binary,depth_rename]
    omega
  unfold w ready at x
  have m := x.left ((Nat.le_add_right _ 64).trans cost)
  have x0 := carry l (x.right ((Nat.le_add_right _ 64).trans cost))
  have a' := carry il a
  have b' := carry il b
  rw [renBinary] at a' b' x0
  have y : Pf Θ (entry e.succ.succ 1 0) 0 := Force.get List.mem_cons_self
  have uv' : Pf Θ (entry e.succ.succ u.succ.succ v.succ.succ) h := carry il uv
  have out := identify (g.map il) (A.map il) D large uv' a' b' x0 y
  have inner : Pf Δ (entry e.succ z.succ j.succ) (h+539) :=
    Force.pad (m.exE (q:=entry e.succ z.succ j.succ) out
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)
  have cap : price (ex w) + 64 ≤ K := by
    rw [price,depth_ex]
    unfold price K at cost
    simp only [w,ready,depth_and,d,binary,depth_rename]
    unfold K
    omega
  exact Force.pad (found.exE (q:=entry e z j) inner cap (of_decide_eq_true rfl)) (by omega)

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end
