import Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardSeed
import Q5Bounds.Q5.Lower.Frontend.CodeSearchSuccessor

/-! # Instantiating the two forced advance laws

The predecessor check and its value check may be newly opened. The final
comparison uses the successor graph for addition and the sum graph with
the fixed argument on the right for multiplication. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force Decide
open DecoderArithmetic.Values (rel renRel)
open private Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p a b c x y z : Fin n} {R : HF.Formula 3}
attribute [local irreducible] checkAt Force.tr rel

open GroundMatrix.Terms
open GroundMatrix.Translation (S)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
variable {h : Nat} {i u : Fin n} {G : HF.Formula 3}

private def arithmeticStep (R G : HF.Formula 3) : HF.Formula 0 :=
  .all (.all (.all (.all (.all (.imp (rename (three 4 3 2) R)
    (.imp (rename (three 3 4 1) Successor.R)
      (.imp (rename (three 2 4 0) G) (rename (three 4 1 0) R))))))))

private theorem reindex (τ : Fin 5 → Fin n) (a b c : Fin 5)
    (t : Pf Γ (tr w p (three (τ a) (τ b) (τ c)) R) d) :
    Pf Γ (tr w p τ (rename (three a b c) R)) d := by
  rw [Force.trRename,SetArithmetic.three_map]
  exact t

private theorem addThree {a t b k : Nat} (l : a ≤ b+k) (r : t ≤ b) :
    max a t+3 ≤ b+(k+3) :=
  Nat.add_le_add_right (max_le l (r.trans (Nat.le_add_right b k))) 3

private theorem addFive {a b k : Nat} (l : a ≤ b+k) :
    max a b+5 ≤ b+(k+5) :=
  Nat.add_le_add_right (max_le l (Nat.le_add_right b k)) 5

private theorem applyAdvance (s : depth R ≤ 200) (k : depth G ≤ 200)
    (L : Force.Laws Γ w) (vp : Pf Γ (Force.valid w p) T)
    (hx : Pf Γ (named w x) T) (hi : Pf Γ (named w i) T) (hu : Pf Γ (named w u) T)
    (hy : Pf Γ (named w y) T) (hz : Pf Γ (named w z) T)
    (law : Pf Γ (tr w p Fin.elim0 (arithmeticStep R G)) h)
    (prev : Pf Γ (tr w p (three x i u) R) d)
    (index : Pf Γ (tr w p (three i x y) Successor.R) d)
    (last : Pf Γ (tr w p (three u x z) G) d) :
    Pf Γ (tr w p (three x y z) R) (max (max h (T+1)) d + 30) := by
  let τ : Fin 5 → Fin n := Fin.cases z (Fin.cases y (Fin.cases u (Fin.cases i
    (Fin.cases x Fin.elim0))))
  let a : HF.Formula 5 := rename (three 4 3 2) R
  let b : HF.Formula 5 := rename (three 3 4 1) Successor.R
  let c : HF.Formula 5 := rename (three 2 4 0) G
  let r : HF.Formula 5 := rename (three 4 1 0) R
  have ha : depth a ≤ 200 := (depth_rename ..).le.trans s
  have hb : depth b ≤ 200 := of_decide_eq_true rfl
  have hc : depth c ≤ 200 := (depth_rename ..).le.trans k
  have hr : depth r ≤ 200 := (depth_rename ..).le.trans s
  have size : depth (a.imp (b.imp (c.imp r))) ≤ 203 := by simp only [depth]; omega
  have l : Pf Γ (tr w p Fin.elim0 (.all (.all (.all (.all (.all
      (a.imp (b.imp (c.imp r))))))))) h := law
  have a₁ := Force.allE (by rw [depth,depth,depth,depth,depth]; unfold B; omega) l hx
  have a₂ := Force.allE (by rw [depth,depth,depth,depth]; unfold B; omega) a₁ hi
  let D := max (max h (T+1)) d
  have a₃ := Force.allE (by rw [depth,depth,depth]; unfold B; omega) a₂ hu
  have a₄ := Force.allE (by rw [depth,depth]; unfold B; omega) a₃ hy
  have a₅ := Force.allE (by rw [depth]; unfold B; omega) a₄ hz
  have h₀ : h ≤ D + 0 := (le_max_left ..).trans (le_max_left ..)
  have t₀ : T+1 ≤ D := (le_max_right ..).trans (le_max_left ..)
  have t₁ : T ≤ D := (Nat.le_succ _).trans t₀
  have all : Pf Γ (tr w p τ (a.imp (b.imp (c.imp r)))) (D+15) :=
    pad a₅ (addThree (addThree (addThree (addThree (addThree h₀ t₁) t₁) t₁) t₁) t₁)
  have v := pad vp t₁
  have t := pad (Force.self L vp) t₀
  have o := Force.mp (σ:=τ) (a:=a) (b:=b.imp (c.imp r)) (size.trans (by decide))
    all v t (pad (reindex (R:=R) τ 4 3 2 prev) (le_max_right ..))
  have q := Force.mp (σ:=τ) (a:=b) (b:=c.imp r) (by simp only [depth,B]; omega)
    o v t (pad (reindex (R:=Successor.R) τ 3 4 1 index) (le_max_right ..))
  have out := Force.mp (σ:=τ) (a:=c) (b:=r) (by simp only [depth,B]; omega)
    q v t (pad (reindex (R:=G) τ 2 4 0 last) (le_max_right ..))
  dsimp only [r] at out
  rw [Force.trRename,SetArithmetic.three_map] at out
  exact pad out (addFive (addFive (addFive (le_refl (D+15)))))

theorem advanceAdd (L : Force.Laws Γ w) (vp : Pf Γ (Force.valid w p) T)
    (hx : Pf Γ (named w x) T) (hi : Pf Γ (named w i) T) (hu : Pf Γ (named w u) T)
    (hy : Pf Γ (named w y) T) (hz : Pf Γ (named w z) T)
    (law : Pf Γ (tr w p Fin.elim0 Addition.advanceF) h)
    (prev : Pf Γ (tr w p (three x i u) S.add) d)
    (index : Pf Γ (tr w p (three i x y) Successor.R) d)
    (last : Pf Γ (tr w p (three u x z) Successor.R) d) :
    Pf Γ (tr w p (three x y z) S.add) (max (max h (T+1)) d + 30) :=
  applyAdvance (R:=S.add) (G:=Successor.R)
    ((AddAdvance.graphDepth (0 : Fin 3) 1 2).le.trans (by decide)) (of_decide_eq_true rfl)
    L vp hx hi hu hy hz law prev index last

theorem advanceMul (L : Force.Laws Γ w) (vp : Pf Γ (Force.valid w p) T)
    (hx : Pf Γ (named w x) T) (hi : Pf Γ (named w i) T) (hu : Pf Γ (named w u) T)
    (hy : Pf Γ (named w y) T) (hz : Pf Γ (named w z) T)
    (law : Pf Γ (tr w p Fin.elim0 Multiplication.advanceF) h)
    (prev : Pf Γ (tr w p (three x i u) S.mul) d)
    (index : Pf Γ (tr w p (three i x y) Successor.R) d)
    (last : Pf Γ (tr w p (three u x z) S.add) d) :
    Pf Γ (tr w p (three x y z) S.mul) (max (max h (T+1)) d + 30) :=
  applyAdvance (R:=S.mul) (G:=S.add)
    ((MulAdvance.productDepth (0 : Fin 3) 1 2).le.trans (by decide))
    ((AddAdvance.graphDepth (0 : Fin 3) 1 2).le.trans (by decide))
    L vp hx hi hu hy hz law prev index last

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end
