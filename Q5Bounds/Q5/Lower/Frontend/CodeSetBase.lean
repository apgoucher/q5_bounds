import Q5Bounds.Q5.Lower.Frontend.CodeSetAtoms

/-! # Order and membership laws that may be used before equality is available -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename)

variable {n m r s d e k : Nat} {Γ : List (HF.Formula n)}
    {Δ : List (HF.Formula m)} {a b : HF.Formula r}
    {p q : Fin n} {σ : Fin r → Fin n}

variable {w : Site n}

structure OrderAt (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  refl (p : Fin n) : Pf Γ ((valid w p).imp (edge w p p)) (2^238)
  trans (p q u : Fin n) : Pf Γ ((valid w p).imp ((valid w q).imp ((valid w u).imp
    ((edge w u q).imp ((edge w q p).imp (edge w u p)))))) (2^238)

structure Preorder (Γ : List (HF.Formula n)) (w : Site n) : Prop extends OrderAt Γ w where
  later : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, extend f Γ Δ →
    OrderAt Δ (w.map f)

theorem Preorder.map {f : Fin n → Fin m} (h : Preorder Γ w) (ι : extend f Γ Δ) :
    Preorder Δ (w.map f) :=
  ⟨h.later ι, fun j => h.later (comp ι j)⟩

def regMem (w : Site n) (p x y : Fin n) :=
  (valid w p).imp ((tr w p (two x y) (N (N (.mem 0 1)))).imp (tr w p (two x y) (.mem 0 1)))

structure MemberLaw (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  regular (p x y : Fin n) : Pf Γ (regMem w p x y) (2^240)
  later : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, extend f Γ Δ →
    ∀ p x y, Pf Δ (regMem (w.map f) p x y) (2^240)

theorem MemberLaw.map {f : Fin n → Fin m} (h : MemberLaw Γ w) (ι : extend f Γ Δ) :
    MemberLaw Δ (w.map f) :=
  ⟨h.later ι, fun j => h.later (comp ι j)⟩

end Q5Bounds.Frontend.SetProof.Force
end
