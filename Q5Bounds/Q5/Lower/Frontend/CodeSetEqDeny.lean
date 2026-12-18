import Q5Bounds.Q5.Lower.Frontend.CodeSetEqDown
import Q5Bounds.Q5.Lower.Frontend.CodeSetActive

/-! # A forced failure of membership rules out equality below it -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction Force
open SetArithmetic (rename two)
open GraphKit (depth depth_and)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private extension from Q5Bounds.Q5.Lower.Frontend.CodeSetAtoms

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z : Fin n} {f : Fin n → Fin m}

namespace EqLogic

variable {r s a b : Fin n} {u : HF.Formula 2}

/-- A single proof will treat the two directions of the equation. -/
def Side (x y a b : Fin n) : Prop :=
  (a = x ∧ b = y) ∨ (a = y ∧ b = x)

theorem Side.map (side : Side x y a b) (f : Fin n → Fin m) : Side (f x) (f y) (f a) (f b) := by
  rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

theorem carryTwo (i : Force.extend f Γ Δ) (h : Pf Γ (tr w p (two x y) u) d) :
    Pf Δ (tr (w.map f) (f p) (two (f x) (f y)) u) d := by
  have t := carryTr i h
  rw [SetArithmetic.two_map] at t
  exact t

private theorem selected (law : Expansion Γ w) (side : Side x y a b)
    (v : Pf Γ (valid w p) 512) (h : Pf Γ (eqAt w p x y) 512) :
    Pf Γ (included w p a b) H := by
  rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (split law v h).1
  · exact (split law v h).2

theorem useEq (o : Force.Preorder Γ w) (law : Expansion Γ w) (side : Side x y a b)
    (v : Pf Γ (valid w q) 512) (t : Pf Γ (valid w s) 512)
    (sq : Pf Γ (edge w s q) (2^239)) (act : Pf Γ (active w q z a) 512)
    (eq : Pf Γ (eqAt w s x y) 512) :
    Pf Γ (memAt w s z b) (H+7) := by
  have h := selected law side t eq
  have l := pad (ap (o.refl s) t) (show max (2^238) 512 + 1 ≤ 2^239 by decide)
  exact atChild (atLower h t l) (active_down o v t sq act)

theorem denyEq (o : Force.Preorder Γ w) (law : Expansion Γ w) (side : Side x y a b)
    (vq : Pf Γ (valid w q) 512) (vr : Pf Γ (valid w r) 512)
    (rq : Pf Γ (edge w r q) 512) (act : Pf Γ (active w q z a) 512)
    (no : Pf Γ (tr w r (two z b) (N (.mem 0 1))) 512) :
    Pf Γ (tr w r (two x y) (N (.eq 0 1))) (H+22) := by
  let Λ := below Γ w r (two x y) (.eq 0 1)
  have i := intoBelow Γ w r (two x y) (.eq 0 1)
  have s : Pf Λ (valid (w.map Fin.succ) 0) 512 := get (.tail _ (.tail _ List.mem_cons_self))
  have sr : Pf Λ (edge (w.map Fin.succ) 0 r.succ) 512 := get (.tail _ List.mem_cons_self)
  have eq : Pf Λ (eqAt (w.map Fin.succ) 0 x.succ y.succ) 512 := by
    unfold eqAt
    rw [← SetArithmetic.two_map Fin.succ]
    exact get List.mem_cons_self
  have link := transAt (o.map i) (carryValid i vq) (carryValid i vr) s sr (carryEdge i rq)
  have m := useEq (o.map i) (law.map i) (side.map Fin.succ)
    (carryValid i vq) s link (carryActive i act) eq
  have bad := Force.mp (a:=.mem 0 1) (b:=.bot) (by decide)
    (carryTwo i no) (pad s (by decide : 512 ≤ H+7)) (pad sr (by decide)) m
  exact Force.impI (a:=.eq 0 1) (b:=.bot) (σ:=two x y) (w:=w) (p:=r) (Γ:=Γ)
    (by decide) bad

end EqLogic
end Q5Bounds.Frontend.SetProof.Atoms
end
