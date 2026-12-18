import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryChecks
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCounter

/-! # The common finite-table obligation for generalization and weakening

Keep the source and target in the scanner's order. Both operations
give a successor equation for the premise arity. In strengthening
the scanner stores the new arity in its extra field instead.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open Recognize (site)
open Row.Rejection (additional)
open Rejection.Probe.Logic (Paid)
open Rejection.Probe.One.Counter (Missing)
open Strong (Pf)

def Countertables : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n} {head : Bool}
    {c d v x y a r N : Fin n},
    Force.extend f Rejection.seeded Γ → Paid Γ additional →
    Pf Γ (numeralF (f 5) (if head then 29 else 30)) 0 →
    Pf Γ (number v) 0 → Pf Γ (empty v) 0 →
    Pf Γ (number c) 512 → Pf Γ (number d) 512 →
    Pf Γ (number x) 512 → Pf Γ (number y) 512 →
    Pf Γ (successor c N) 0 → d = (if head then N else c) → (head = false → a = N) →
    Pf Γ ((scanned head true (f (site 2)) (f (site 4)) (f (site 3)) N v x y).imp .bot) 0 →
    (∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ s, AddSeed.Pf Δ (number s) 0 →
      Missing Δ (g ∘ f) (g c) (g d) (g v) (g x) (g y) (g a) (g r) s →
      Pf Δ .bot (2^238+4096+4096)) →
    Pf Γ .bot (2^238+2^237)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
