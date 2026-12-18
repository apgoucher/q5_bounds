import Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueEquality

/-! # Extensionality for the graph comparison

At a stronger condition, specialize the forced membership equivalence to
each live name in the inclusion test. Each projected implication acts at
that condition. The active children are live by name closure.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open GroundMatrix.Terms
open Force
variable {n d h : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}

open Decide (belowI forallI NameClosure InclusionTest)

private def forward : HF.Formula 3 := .imp (.mem 0 2) (.mem 0 1)
private def backward : HF.Formula 3 := .imp (.mem 0 1) (.mem 0 2)
private def same : HF.Formula 2 := .all (andF forward backward)

private theorem inclusions (A : Foundation.Data Γ w) (σ : Fin 2 → Fin n)
    (v : Pf Γ (Force.valid w p) 512) (t : Pf Γ (tr w p σ same) 512) :
    InclusionTest Γ w p (σ 1) (σ 0) ∧ InclusionTest Γ w p (σ 0) (σ 1) := by
  constructor
  · intro m Δ f i q x vq e live l
    let τ : Fin 3 → Fin m := Fin.cases x (f ∘ σ)
    have k := Force.allE (r:=2) (u:=andF forward backward) (of_decide_eq_true rfl)
      (carryTr i t) live
    have imp := Decide.firstAt (σ:=τ) (P:=forward) (Q:=backward) (A.map i).order (carryValid i v)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) k
    have left : Pf Δ (tr (w.map f) q τ (.mem 0 2)) Decide.H := l
    have out := Force.mp (r:=3) (σ:=τ) (a:=.mem 0 2) (b:=.mem 0 1) (e:=Decide.H)
      (of_decide_eq_true rfl) imp (pad vq (by decide)) (pad e (by decide)) left
    exact pad out (by decide)
  · intro m Δ f i q x vq e live r
    let τ : Fin 3 → Fin m := Fin.cases x (f ∘ σ)
    have k := Force.allE (r:=2) (u:=andF forward backward) (of_decide_eq_true rfl)
      (carryTr i t) live
    have imp := Decide.secondAt (σ:=τ) (P:=forward) (Q:=backward) (A.map i).order (carryValid i v)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) k
    have right : Pf Δ (tr (w.map f) q τ (.mem 0 1)) Decide.H := r
    have out := Force.mp (r:=3) (σ:=τ) (a:=.mem 0 1) (b:=.mem 0 2) (e:=Decide.H)
      (of_decide_eq_true rfl) imp (pad vq (by decide)) (pad e (by decide)) right
    exact pad out (by decide)

private theorem extAt (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (p : Fin n) (σ : Fin 2 → Fin n)
    (x : Pf Γ (named w (σ 1)) 512) (y : Pf Γ (named w (σ 0)) 512) :
    Pf Γ (tr w p σ (same.imp (.eq 1 0))) (2^247+34) := by
  refine belowI (d:=2^247+24) (of_decide_eq_true rfl) ?_
  intro m Δ f i q v _ t
  obtain ⟨a,b⟩ := inclusions (A.map i) (f ∘ σ) v t
  exact Decide.equalByMembers (x:=f (σ 1)) (y:=f (σ 0)) (A.map i) (C.map i)
    v (carry i x) (carry i y) a b

attribute [local irreducible] Force.tr

private theorem extOne (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (p : Fin n) (σ : Fin 1 → Fin n) (l : Pf Γ (named w (σ 0)) 512) :
    Pf Γ (tr w p σ (.all (same.imp (.eq 1 0)))) (2^247+40) := by
  refine forallI (d:=2^247+34) (of_decide_eq_true rfl) ?_
  intro k Θ g j y r
  let τ : Fin 2 → Fin k := Fin.cases y (g ∘ σ)
  exact extAt (A.map j) (C.map j) (g p) τ (carry j l) r

theorem ext (A : Foundation.Data Γ w) (C : NameClosure Γ w) (p : Fin n) :
    Pf Γ (tr w p Fin.elim0 GroundMatrix.Equality.extF) (2^247+46) := by
  rw [show GroundMatrix.Equality.extF = .all (.all (same.imp (.eq 1 0))) from rfl]
  refine forallI (d:=2^247+40) (of_decide_eq_true rfl) ?_
  intro m Δ f i x l
  let τ : Fin 1 → Fin m := Fin.cases x (f ∘ Fin.elim0)
  exact extOne (A.map i) (C.map i) (f p) τ l

theorem equalities (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (vp : Pf Γ (Force.valid w p) T) (large : 2^247+46 ≤ h) : Equalities Γ w p h :=
  ⟨pad (refl A vp) (le_trans (by decide) large),
    pad (symm A p) (le_trans (by decide) large),
    pad (trans A p) (le_trans (by decide) large),
    pad (mem A p) (le_trans (by decide) large),
    pad (ext A C p) large⟩

theorem run (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (vp : Pf Γ (Force.valid w p) T) (a : Inputs Γ w p h) (large : 2^247+46 ≤ h) :
    Results Γ w p (h+173180) :=
  translate A.order vp a (equalities A C vp large) (le_trans (by decide) large)

end Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique
end
