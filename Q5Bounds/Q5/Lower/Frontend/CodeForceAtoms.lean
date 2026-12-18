import Q5Bounds.Q5.Lower.Frontend.CodeSetEq

/-! # Atomic premises for simultaneous substitution under forcing

The site, live slots and condition may be renamed together. No law of
substitution for a quantified formula is assumed. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0
open SetArithmetic (rename two)
open GraphKit (depth)
open Atoms.EqLogic
variable {n m r d e h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z t : Fin n} {f : Fin n → Fin m}
    {σ τ : Fin r → Fin n} {u : HF.Formula r}

structure CongruenceAt (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  refl {p x : Fin n} : Pf Γ (valid w p) (T+64) → Pf Γ (named w x) (T+64) →
    Pf Γ (eqAt w p x x) (2^248)
  symm {p x y : Fin n} : Pf Γ (valid w p) (T+64) →
    Pf Γ (named w x) (T+64) → Pf Γ (named w y) (T+64) →
    Pf Γ ((eqAt w p x y).imp (eqAt w p y x)) (2^248)
  trans {p x y z : Fin n} : Pf Γ (valid w p) (T+64) →
    Pf Γ (named w x) (T+64) → Pf Γ (named w y) (T+64) → Pf Γ (named w z) (T+64) →
    Pf Γ ((eqAt w p x y).imp ((eqAt w p y z).imp (eqAt w p x z))) (2^248)
  mem {p x y z t : Fin n} : Pf Γ (valid w p) (T+64) →
    Pf Γ (named w x) (T+64) → Pf Γ (named w y) (T+64) →
    Pf Γ (named w z) (T+64) → Pf Γ (named w t) (T+64) →
    Pf Γ ((eqAt w p x y).imp ((eqAt w p z t).imp
      ((memAt w p x z).imp (memAt w p y t)))) (2^248)

def Congruence (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    extend f Γ Δ → CongruenceAt Δ (w.map f)

theorem Congruence.map (eqs : Congruence Γ w) (i : extend f Γ Δ) :
    Congruence Δ (w.map f) := fun j => eqs (comp i j)

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

theorem sameContext (Γ : List (HF.Formula n)) : extend id Γ Γ := by
  intro a ha
  rwa [renameId]

theorem addContext (Γ : List (HF.Formula n)) (a : HF.Formula n) :
    extend id Γ (a :: Γ) :=
  fun b hb => .tail _ (sameContext Γ b hb)

theorem Congruence.here (eqs : Congruence Γ w) : CongruenceAt Γ w :=
  eqs (sameContext Γ)

theorem Congruence.refl (eqs : Congruence Γ w) (v : Pf Γ (valid w t) (T+64))
    (a : Pf Γ (named w x) (T+64)) : Pf Γ (eqAt w t x x) (2^248) :=
  eqs.here.refl v a

end Q5Bounds.Frontend.SetProof.Force
end
