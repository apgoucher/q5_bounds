import Q5Bounds.Q5.Lower.Frontend.CodePermutationReverseLayer

/-! # Reversing both covers using the very same witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

namespace Reverse
open Order.Compose (Hit Goal done)

def Member (Γ : List (HF.Formula n)) (t : Target) (G T : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ v w, Pf Δ (layer 4 (f G) v) 1024 →
    Pf Δ (member t (f G) (f T) v w) 24 → Pf Δ (member t (f G) (f T) w v) (2^203)

theorem Member.map (h : Member Γ t G T) (i : Force.extend f Γ Δ) :
    Member Δ t (f G) (f T) := fun j => h (comp i j)

private theorem someBound (t : Target) (G T v w x : Fin n) :
    depth (ex (andF (.mem 0 x.succ) (member t G.succ T.succ v.succ 0))) ≤ 430 ∧
    depth (ex (andF (.mem 0 x.succ) (member t G.succ T.succ 0 w.succ))) ≤ 430 := by
  have := depMember t G.succ T.succ v.succ 0
  have := depMember t G.succ T.succ 0 w.succ
  simp only [depth_ex,depth_and,depth]; omega

private theorem toRight (c : Pf Γ (covers t G T x y) 13248)
    (u : Member Γ t G T) (b : Pf Γ (before 4 G x) 0)
    (m : Pf Γ (.mem v x) 0) :
    Goal Γ (ex (andF (.mem 0 y.succ) (member t G.succ T.succ 0 v.succ))) (2^203+84) := by
  have p := Hit.mk (forward c (pad m (by decide))) (someBound t G T v v y).1
  have i := Order.added (andF (.mem 0 y.succ) (member t G.succ T.succ v.succ 0)) Γ
  have a := carry i (descend (by decide) b m)
  rw [renLayer] at a
  have r := u i v.succ 0 (pad a (by decide)) p.opened.right.pf
  refine p.elim (e:=2^203+36) ?_
  rw [Line.rename_ex]
  apply Goal.witness 0 (d:=2^203+24)
  simp only [Line.rename_and,rename,renMember]
  exact (done p.opened.left.pf).leftRight (done r)

private theorem toLeft (c : Pf Γ (covers t G T x y) 13248)
    (u : Member Γ t G T) (b : Pf Γ (before 4 G x) 0)
    (m : Pf Γ (.mem w y) 0) :
    Goal Γ (ex (andF (.mem 0 x.succ) (member t G.succ T.succ w.succ 0))) (2^203+84) := by
  have p := Hit.mk (backward c (pad m (by decide))) (someBound t G T w w x).2
  have i := Order.added (andF (.mem 0 x.succ) (member t G.succ T.succ 0 w.succ)) Γ
  have a := carry i b
  rw [renBefore] at a
  have d := descend (by decide) a p.opened.left.pf
  have r := u i 0 w.succ (pad d (by decide)) p.opened.right.pf
  refine p.elim (e:=2^203+36) ?_
  rw [Line.rename_ex]
  apply Goal.witness 0 (d:=2^203+24)
  simp only [Line.rename_and,rename,renMember]
  exact (done p.opened.left.pf).leftRight (done r)

theorem swapCovers (c : Pf Γ (covers t G T x y) 13248)
    (u : Member Γ t G T) (b : Pf Γ (before 4 G x) 0) :
    Pf Γ (covers t G T y x) (2^203+114) := by
  have i := Order.added (.mem 0 y.succ) Γ
  have j := Order.added (.mem 0 x.succ) Γ
  have c₁ := carry i c
  have c₂ := carry j c
  have b₁ := carry i b
  have b₂ := carry j b
  rw [renCovers] at c₁ c₂
  rw [renBefore] at b₁ b₂
  have l := toLeft (w:=0) c₁ (u.map i) b₁ (get List.mem_cons_self)
  have r := toRight (v:=0) c₂ (u.map j) b₂ (get List.mem_cons_self)
  exact l.imp.all.leftRight r.imp.all ((depCovers t G T y x).trans (by decide))
end Reverse
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
