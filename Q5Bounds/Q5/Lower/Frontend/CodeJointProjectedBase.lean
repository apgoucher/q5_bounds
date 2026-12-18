import Q5Bounds.Q5.Lower.Frontend.CodeJointActivity

/-! # What is required of a projected condition

The projected condition is chosen after the child is known to be
low. Supply a single valid condition above q and low in the head.
It must retain all comparisons against low tags. Predicate descent
is required at that condition on the given child only. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open GraphKit.Orders (inLevelF dep_in)
open Force (Pf Site K get pad ap carry comp carryValid)
open Order.Compose
open Decide
open Q5Bounds.Choice.SetForcing
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {A j q r z t c L s : Fin n}
attribute [local irreducible] Force.tr Atoms.EqLogic.active
open Force (T)
variable {x y u v α β : Fin n} {ρ : Fin 4 → Fin n} {P : HF.Formula 5}

def Projected (Γ : List (HF.Formula n)) (w : Site n) (L A : Fin n)
    (ρ : Fin 4 → Fin n) (P : HF.Formula 5) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q t, Pf Δ (Force.valid (w.map f) q) 512 →
      Pf Δ (Atoms.EqLogic.active (w.map f) q t (f A)) 512 → Pf Δ (.mem t (f L)) 512 →
      ∀ X : HF.Formula m, depth X ≤ 430 →
        (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
          ∀ r, Pf Ξ (.mem r (g (f L))) (2^220) →
            Pf Ξ (Force.valid (w.map (g ∘ f)) r) 512 →
            Pf Ξ (Force.edge (w.map (g ∘ f)) (g q) r) (2^239) →
            Activity.Compare Ξ (w.map (g ∘ f)) (g (f L)) (g q) r →
            (Pf Ξ (Select.At (w.map (g ∘ f)) (g q) (g t) (g ∘ f ∘ ρ) P) (36*T) →
              Pf Ξ (Select.At (w.map (g ∘ f)) r (g t) (g ∘ f ∘ ρ) P) (38*T)) →
            Pf Ξ (rename g X) (40*T)) →
        Pf Δ X (41*T)

theorem Projected.map (p : Projected Γ w L A ρ P) (i : Force.extend f Γ Δ) :
    Projected Δ (w.map f) (f L) (f A) (f ∘ ρ) P := fun j => p (comp i j)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Filter
end
