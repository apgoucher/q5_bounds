import Q5Bounds.Q5.Lower.Frontend.CodeRowRankLevel

/-! # Choosing finitely many intermediate levels below a limit ordinal -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Choice.SetForcing.Term (rowF)
open GraphKit.Orders (coordinateF inLevelF regularF dep_in)
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {σ : Fin n → Fin m} {s t a b c x y z u v w j : Fin n}

namespace Rank

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

inductive Steps (Γ : List (HF.Formula n)) (c : Fin n) : Fin n → Nat → Prop
  | nil : Steps Γ c c 0
  | next {r u : Fin n} {k : Nat} : Steps Γ c r k → Pf Γ (.mem r u) 24 →
      Layer Γ u → Steps Γ c u (k+1)

theorem Steps.map (a : Steps Γ c s d) (f : Force.extend σ Γ Δ) :
    Steps Δ (σ c) (σ s) d := by
  induction a with
  | nil => exact .nil
  | next _ i l ih => exact ih.next (Force.carry f i) (l.map f)

theorem Top.room {k : Nat} (h : Top Γ t) (steps : Steps Γ c s k)
    (i : Pf Γ (.mem s t) 24) (w : Fin n) (l : Nat)
    (run : ∀ {m : Nat} {Δ : List (HF.Formula m)} {σ : Fin n → Fin m},
      Force.extend σ Γ Δ → Top Δ (σ t) → ∀ r, Steps Δ (σ c) r (k+l) →
      Pf Δ (.mem r (σ t)) 24 → Pf Δ (inLevelF (σ w) (σ t)) (2^120)) :
    Pf Γ (inLevelF w t) (2^120 + 48*l) := by
  induction l generalizing n k with
  | zero =>
    have idMap : Force.extend id Γ Γ := by
      intro p hp
      rwa [renameId]
    rw [Nat.mul_zero,Nat.add_zero]
    exact run (σ:=id) (Δ:=Γ) idMap h s steps i
  | succ l ih =>
    let P := andF (.mem s.succ 0) (.mem 0 t.succ)
    have hit := h.limit i
    have f := added P Γ
    have top := h.map f
    have st := (steps.map f).next hit.opened.left.pf (top.below hit.opened.right.pf)
    apply pad (d:=max 99 (2^120 + 48*l)+48) _ (by omega)
    refine hit.elim (e:=2^120 + 48*l) ?_ (small (dep_in ..))
    rw [renIn]
    apply done
    apply ih (n:=n+1) (k:=k+1) (w:=w.succ) top st hit.opened.right.pf
    intro m Δ σ g t' r b p
    rw [show k+1+l = k+l.succ by omega] at b
    exact run (σ:=σ ∘ Fin.succ) (Δ:=Δ) (Force.comp f g) t' r b p

end Rank
end Q5Bounds.Frontend.SetProof.Order.Compose
end
