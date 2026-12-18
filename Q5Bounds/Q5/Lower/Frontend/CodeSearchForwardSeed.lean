import Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardBase
import Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueBase

/-! # The two seed laws on live checks -/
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
variable {h : Nat}

theorem forceSeedAdd (L : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) T)
    (a : ForcedUnique.Inputs Γ w p h) (e : ForcedUnique.Equalities Γ w p h) (large : 3*T ≤ h) :
    Pf Γ (tr w p Fin.elim0 Addition.seedF) (h+16400) :=
  ForcedUnique.forceProof (d:=820) L v a e large (AddSeed.add.initial.weaken fun _ i =>
    .tail _ (.tail _ i))

theorem forceSeedMul (L : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) T)
    (a : ForcedUnique.Inputs Γ w p h) (e : ForcedUnique.Equalities Γ w p h) (large : 3*T ≤ h) :
    Pf Γ (tr w p Fin.elim0 Multiplication.seedF) (h+16400) :=
  ForcedUnique.forceProof (d:=820) L v a e large (AddSeed.multiply.initial.weaken fun _ i =>
    .tail _ (.tail _ i))

private def initial (R : HF.Formula 3) (i : Fin 2) : HF.Formula 0 :=
  .all (.all (.imp (rename (fun _ : Fin 1 => 1) (number 0))
    (.imp (rename (fun _ : Fin 1 => 0) (empty 0)) (rename (three 1 0 i) R))))

private theorem specializeSeed (s : depth R ≤ 200) (i : Fin 2)
    (L : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) T)
    (hx : Pf Γ (named w x) T) (hy : Pf Γ (named w y) T)
    (law : Pf Γ (tr w p Fin.elim0 (initial R i)) h)
    (num : Pf Γ (Decide.numeric w p x) (80*T))
    (emp : Pf Γ (tr w p (fun _ : Fin 1 => y) (empty 0)) (80*T)) :
    Pf Γ (tr w p (three x y (Fin.cases y (Fin.cases x Fin.elim0) i)) R)
      (max h (80*T)+16) := by
  let τ : Fin 2 → Fin n := Fin.cases y (Fin.cases x (Fin.elim0 : Fin 0 → Fin n))
  let a : HF.Formula 2 := rename (fun _ : Fin 1 => 1) (number 0)
  let b : HF.Formula 2 := rename (fun _ : Fin 1 => 0) (empty 0)
  let c := rename (three 1 0 i) R
  have ha : depth a ≤ 200 := of_decide_eq_true rfl
  have hb : depth b ≤ 200 := of_decide_eq_true rfl
  have hc : depth c ≤ 200 := by rw [show c = rename (three 1 0 i) R from rfl,depth_rename]; exact s
  have l : Pf Γ (tr w p Fin.elim0 (.all (.all (a.imp (b.imp c))))) h := law
  have u := Force.allE (by simp only [depth,B]; omega) l hx
  have t := Force.allE (by simp only [depth,B]; omega) u hy
  have x₀ : Pf Γ (tr w p τ a) (80*T) := by
    dsimp only [a]
    rw [Force.trRename]
    exact num
  have y₀ : Pf Γ (tr w p τ b) (80*T) := by
    dsimp only [b]
    rw [Force.trRename]
    exact emp
  have m := Force.mp (σ:=τ) (a:=a) (b:=b.imp c) (e:=80*T)
    (by simp only [depth,B]; omega) t (pad v (by decide)) (pad (Force.self L v) (by decide)) x₀
  have o := Force.mp (σ:=τ) (a:=b) (b:=c) (e:=80*T)
    (by simp only [depth,B]; omega) m (pad v (by decide)) (pad (Force.self L v) (by decide)) y₀
  dsimp only [c] at o
  rw [Force.trRename,SetArithmetic.three_map] at o
  exact pad o (by unfold T; omega)

theorem seedAdd (L : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) T)
    (hx : Pf Γ (named w x) T) (hy : Pf Γ (named w y) T)
    (law : Pf Γ (tr w p Fin.elim0 Addition.seedF) h)
    (num : Pf Γ (Decide.numeric w p x) (80*T))
    (emp : Pf Γ (tr w p (fun _ : Fin 1 => y) (empty 0)) (80*T)) :
    Pf Γ (tr w p (three x y x) S.add) (max h (80*T)+16) :=
  specializeSeed (R:=S.add) ((AddAdvance.graphDepth (0 : Fin 3) 1 2).le.trans (by decide))
    1 L v hx hy law num emp

theorem seedMul (L : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) T)
    (hx : Pf Γ (named w x) T) (hy : Pf Γ (named w y) T)
    (law : Pf Γ (tr w p Fin.elim0 Multiplication.seedF) h)
    (num : Pf Γ (Decide.numeric w p x) (80*T))
    (emp : Pf Γ (tr w p (fun _ : Fin 1 => y) (empty 0)) (80*T)) :
    Pf Γ (tr w p (three x y y) S.mul) (max h (80*T)+16) :=
  specializeSeed (R:=S.mul) ((MulAdvance.productDepth (0 : Fin 3) 1 2).le.trans (by decide))
    0 L v hx hy law num emp

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end
