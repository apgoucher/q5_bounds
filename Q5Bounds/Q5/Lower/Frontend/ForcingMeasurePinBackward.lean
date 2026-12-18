import Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinBase

/-! # Reverse transfer below the pin

Introduce a fresh early refinement assuming the forced negation. Two
existential eliminations open a joint lower bound and a graph image.
A contradiction at that lower bound proves forced double negation at
the projection, so regularity proves the original formula there.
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

theorem Moves.map (M : Moves Γ E F e σ τ a h) (i : Force.extend f Γ Δ) :
    Moves Δ (E.map f) (F.map f) (f e) (f ∘ σ) (f ∘ τ) a h := by
  intro l Λ g j d y vd ep u
  exact M (Force.comp i j) d y vd ep u

theorem At.impossible (A : At Γ E F e p q) (vd : Pf Γ (valid E d) T)
    (meet : Pf Γ (joint F q d) h) (total : Pf Γ (image e d) h)
    (M : Moves Γ E F e σ τ (N a) h)
    (sm : depth a ≤ 2^220) (large : 2*T ≤ h)
    (no : Pf Γ (tr E d σ (N a)) 0) (yes : Pf Γ (tr F q τ a) h) :
    Pf Γ .bot (h+105) := by
  let b := together (F.map Fin.succ) 0 q.succ d.succ
  let Δ := b :: Γ.map (rename Fin.succ)
  let z := entry e.succ.succ d.succ.succ 0
  let Θ := z :: Δ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ j => .tail _ (List.mem_map_of_mem j)
  have j : Force.extend Fin.succ Δ Θ := fun _ k => .tail _ (List.mem_map_of_mem k)
  have k := Force.comp i j
  have u : Pf Θ z 0 := Force.get List.mem_cons_self
  have t : Pf Θ (together (F.map (Fin.succ ∘ Fin.succ)) 1 q.succ.succ d.succ.succ) 0 :=
    Force.get (.tail _ (List.mem_map_of_mem (f:=rename Fin.succ)
      (show b ∈ Δ from List.mem_cons_self)))
  have v := carryValid k vd
  have neg := M k d.succ.succ 0 v u (carryTr k no)
  have bot := (A.map k).conflict v t u sm large (carryTr k yes) neg
  have y : Pf Δ (image e.succ d.succ) h := carry i total
  have out : Pf Δ .bot (h+57) :=
    Force.pad (y.exE (q:=.bot) bot (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)
  exact Force.pad (meet.exE (q:=.bot) out (of_decide_eq_true rfl) (of_decide_eq_true rfl))
    (by omega)

/-- Signed reverse transport at an arbitrary projection. Only the
negative image law is required for this direction. -/
theorem At.backward (A : At Γ E F e p q) (early : Laws Γ E)
    (vc : Pf Γ (valid E c) T) (meet : Refine Γ E F q c h) (total : Total Γ E e h)
    (M : Moves Γ E F e σ τ (N a) h)
    (sm : depth a ≤ 2^220) (large : 2*T ≤ h) (yes : Pf Γ (tr F q τ a) h) :
    Pf Γ (tr E c σ a) (h+119) := by
  have i := Force.intoBelow Γ E c σ (N a)
  have vd := Force.topValid Γ E c σ (N a)
  have dc := Force.topEdge Γ E c σ (N a)
  have bot := (A.map i).impossible vd (meet i 0 vd dc) (total i 0 vd)
    (Moves.map M i) sm large (Force.get List.mem_cons_self) (carryTr i yes)
  have cost : depth (N (N a)) ≤ B+4 := by simp only [depth,B]; omega
  have nn : Pf Γ (tr E c σ (N (N a))) (h+115) :=
    Force.impI cost (d:=h+105) bot
  exact Force.dneBound (base:=2*T) (cap:=2^220) (by decide) (by decide)
    early sm vc (large.trans (Nat.le_add_right h 115)) nn

end Q5Bounds.Frontend.SetProof.Measure.Pinned
end
