import Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueExt

/-! # Applying forced uniqueness to two arithmetic tests

The four universal binders are instantiated at live names. Both
implications are used at the original condition, so comparison of
outputs requires no choice of a graph witnessing either test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open GroundMatrix.Terms
open Force
variable {n d h : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p : Fin n}

open SetArithmetic (three rename)
open GraphKit (depth_rename)
open GroundMatrix.Translation (S)
open Atoms.EqLogic (eqAt)
variable {x y u v : Fin n} {e : Nat}
attribute [local irreducible] Force.tr

private def unique (R : HF.Formula 3) : HF.Formula 0 :=
  .all (.all (.all (.all (.imp (rename (three 3 2 1) R)
    (.imp (rename (three 3 2 0) R) (.eq 1 0))))))

private theorem assign (R : HF.Formula 3) (τ : Fin 4 → Fin n) (a b c : Fin 4)
    (z : Pf Γ (tr w p (three (τ a) (τ b) (τ c)) R) d) :
    Pf Γ (tr w p τ (rename (three a b c) R)) d := by
  have l := CodeInduction.Line.Ground.translateRename R (three a b c)
    p w.carrier w.order w.names τ
  rw [SetArithmetic.three_map] at l
  unfold tr at z ⊢
  rw [l]
  exact z

private theorem atOutput (σ : Fin 4 → Fin n) :
    tr w p σ (.eq 1 0) = eqAt w p (σ 1) (σ 0) := by
  unfold eqAt tr
  rfl

private theorem bound {t a b c : Nat} :
    max (max (max (max (max (max a t + 3) t + 3) t + 3) t + 3) (max (t+1) b) + 5)
      (max (t+1) c) + 5 ≤ max (max a t) (max b c) + 22 := by
  let M := max (max a t) (max b c)
  have z : max a t ≤ M := le_max_left ..
  have v : t ≤ M := (le_max_right ..).trans z
  have r : max (t+1) b ≤ M+12 := by unfold M; omega
  have s : max (t+1) c ≤ M+17 := by unfold M; omega
  have f : max (max (max (max a t + 3) t + 3) t + 3) t + 3 ≤ M+12 := by
    omega
  exact Nat.add_le_add_right (max_le (Nat.add_le_add_right (max_le f r) 5) s) 5

private theorem applyUnique {R : HF.Formula 3} (sm : depth R ≤ 129)
    (L : Laws Γ w) (vp : Pf Γ (Force.valid w p) T)
    (hx : Pf Γ (named w x) T) (hy : Pf Γ (named w y) T)
    (hu : Pf Γ (named w u) T) (hv : Pf Γ (named w v) T)
    (law : Pf Γ (tr w p Fin.elim0 (unique R)) h)
    (l : Pf Γ (tr w p (three x y u) R) d) (r : Pf Γ (tr w p (three x y v) R) e) :
    Pf Γ (eqAt w p u v) (max (max h T) (max d e) + 22) := by
  let τ : Fin 4 → Fin n := Fin.cases v (Fin.cases u (Fin.cases y (Fin.cases x Fin.elim0)))
  let a : HF.Formula 4 := rename (three 3 2 1) R
  let b : HF.Formula 4 := rename (three 3 2 0) R
  have s : depth (a.imp (b.imp (.eq 1 0))) ≤ 131 := by
    simp only [a,b,depth,depth_rename]; omega
  have t : depth (b.imp (.eq 1 0)) ≤ B+4 := by
    simp only [b,depth,depth_rename,B]; omega
  have f : Pf Γ (tr w p Fin.elim0 (.all (.all (.all (.all (a.imp (b.imp (.eq 1 0))))))))
      h := law
  have a₁ := Force.allE (by rw [depth,depth,depth,depth]; unfold B; omega) f hx
  have a₂ := Force.allE (by rw [depth,depth,depth]; unfold B; omega) a₁ hy
  have a₃ := Force.allE (by rw [depth,depth]; unfold B; omega) a₂ hu
  have a₄ := Force.allE (by rw [depth]; unfold B; omega) a₃ hv
  have e₁ := Force.mp (σ:=τ) (a:=a) (b:=b.imp (.eq 1 0)) (e:=max (T+1) d)
    (s.trans (by decide)) a₄ (pad vp (by omega)) (pad (Force.self L vp) (by omega))
    (pad (assign R τ 3 2 1 l) (by omega))
  have e₂ := Force.mp (σ:=τ) (a:=b) (b:=.eq 1 0) (e:=max (T+1) e)
    t e₁ (pad vp (by omega)) (pad (Force.self L vp) (by omega))
    (pad (assign R τ 3 2 0 r) (by omega))
  rw [atOutput] at e₂
  exact pad e₂ bound

theorem Results.addAt (a : Results Γ w p h) (L : Laws Γ w) (vp : Pf Γ (Force.valid w p) T)
    (hx : Pf Γ (named w x) T) (hy : Pf Γ (named w y) T)
    (hu : Pf Γ (named w u) T) (hv : Pf Γ (named w v) T)
    (l : Pf Γ (tr w p (three x y u) S.add) d) (r : Pf Γ (tr w p (three x y v) S.add) e) :
    Pf Γ (eqAt w p u v) (max (max h T) (max d e) + 22) :=
  applyUnique (R:=S.add) ((AddAdvance.graphDepth (0 : Fin 3) 1 2).le.trans (by decide))
    L vp hx hy hu hv a.add l r

theorem Results.mulAt (a : Results Γ w p h) (L : Laws Γ w) (vp : Pf Γ (Force.valid w p) T)
    (hx : Pf Γ (named w x) T) (hy : Pf Γ (named w y) T)
    (hu : Pf Γ (named w u) T) (hv : Pf Γ (named w v) T)
    (l : Pf Γ (tr w p (three x y u) S.mul) d) (r : Pf Γ (tr w p (three x y v) S.mul) e) :
    Pf Γ (eqAt w p u v) (max (max h T) (max d e) + 22) :=
  applyUnique (R:=S.mul) (MulAdvance.productDepth (0 : Fin 3) 1 2).le L vp hx hy hu hv a.mul l r

end Q5Bounds.Frontend.SetProof.Search.Reflection.ForcedUnique
end
