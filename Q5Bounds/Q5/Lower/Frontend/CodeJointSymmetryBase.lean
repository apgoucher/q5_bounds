import Q5Bounds.Q5.Lower.Frontend.CodeJointSelect

/-! # Lifting conditions and names in both directions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open Decide
variable {n m r d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q : Fin n}
    {σ τ : Fin r → Fin n} {u : HF.Formula r}
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
attribute [local irreducible] Force.tr

abbrev Relation := ∀ {n r : Nat}, List (HF.Formula n) → Site n → Fin n → Fin n →
    (Fin r → Fin n) → (Fin r → Fin n) → Prop

structure Moves (R : Relation) : Prop where
  reindex : ∀ {n m r} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q : Fin n} {σ τ : Fin r → Fin n},
    R Γ w p q σ τ → Force.extend f Γ Δ →
    R Δ (w.map f) (f p) (f q) (f ∘ σ) (f ∘ τ)
  flip : ∀ {n r} {Γ : List (HF.Formula n)} {w : Site n}
    {p q : Fin n} {σ τ : Fin r → Fin n}, R Γ w p q σ τ → R Γ w q p τ σ
  below : ∀ {n r d} {Γ : List (HF.Formula n)} {w : Site n}
    {p q t : Fin n} {σ τ : Fin r → Fin n} {X : HF.Formula n},
    R Γ w p q σ τ → Pf Γ (Force.valid w t) 512 → Pf Γ (edge w t q) 512 →
    depth X ≤ 40000 → 32*T ≤ d →
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ s, Pf Δ (Force.valid (w.map f) s) 512 → Pf Δ (edge (w.map f) s (f p)) 512 →
      R Δ (w.map f) s (f t) (f ∘ σ) (f ∘ τ) → Pf Δ (rename f X) d) →
    Pf Γ X (d+2^218)
  name : ∀ {n r d} {Γ : List (HF.Formula n)} {w : Site n}
    {p q y : Fin n} {σ τ : Fin r → Fin n} {X : HF.Formula n},
    R Γ w p q σ τ → Pf Γ (named w y) 512 → depth X ≤ 40000 → 32*T ≤ d →
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x, Pf Δ (named (w.map f) x) 512 →
      R Δ (w.map f) (f p) (f q) (Fin.cases x (f ∘ σ)) (Fin.cases (f y) (f ∘ τ)) →
      Pf Δ (rename f X) d) → Pf Γ X (d+2^218)

structure Incidence (R : Relation) : Prop extends Moves R where
  validity : ∀ {n r} {Γ : List (HF.Formula n)} {w : Site n}
    {p q : Fin n} {σ τ : Fin r → Fin n}, R Γ w p q σ τ → Pf Γ (Force.valid w p) 512
  live : ∀ {n r} {Γ : List (HF.Formula n)} {w : Site n}
    {p q : Fin n} {σ τ : Fin r → Fin n}, R Γ w p q σ τ → ∀ i, Pf Γ (named w (σ i)) 512
  data : ∀ {n r} {Γ : List (HF.Formula n)} {w : Site n}
    {p q : Fin n} {σ τ : Fin r → Fin n}, R Γ w p q σ τ → Foundation.Data Γ w
  closed : ∀ {n r} {Γ : List (HF.Formula n)} {w : Site n}
    {p q : Fin n} {σ τ : Fin r → Fin n}, R Γ w p q σ τ → Decide.NameClosure Γ w
  eq : ∀ {n r} {Γ : List (HF.Formula n)} {w : Site n}
    {p q : Fin n} {σ τ : Fin r → Fin n}, R Γ w p q σ τ → ∀ i j, Pf Γ
      ((tr w p σ (.eq i j)).imp (tr w q τ (.eq i j))) (32*T)
  active : ∀ {n r} {Γ : List (HF.Formula n)} {w : Site n}
    {p q : Fin n} {σ τ : Fin r → Fin n}, R Γ w p q σ τ → ∀ i j, Pf Γ
      ((Atoms.EqLogic.active w p (σ i) (σ j)).imp (Atoms.EqLogic.active w q (τ i) (τ j))) (32*T)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry
end
