import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryDeny

/-! # Closure alone suffices for the two nonsubstitution comparisons -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0
open Row.Unary.Alignment (Countertables)
open Trail (Fits Small)

def Need (test : ∀ {n : Nat}, List (HF.Formula n) → Fin n → (Fin 21 → Fin n) → Prop) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n} {head : Bool}
    {c d v x y N R l C M w : Fin n},
    Record Γ head f c d v x y N R l C M w →
    ∀ L Z l₀ D M₀ a r,
    Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4) →
    Small Γ L R (2^230) → Small Γ L l (2^230) → Small Γ L C (2^230) → Small Γ L M (2^230) →
    let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v x y a r) R l C M
    test Γ L σ

def ChecksFor (test : MatrixEval.P) : Prop :=
  Need fun Γ _ σ => Fits Γ (check.view σ test) bound

theorem fromClosures
    (auxiliary : ChecksFor MatrixEval.RejectPath.Unary.extraCheck)
    (closed : ChecksFor MatrixEval.RejectPath.Unary.closeCheck) : Countertables := by
  apply tables
  intro n Γ f head c d v x y N R l C M w recd L Z l₀ D M₀ a r bounded bR bl bC bM
  exact ⟨auxiliary recd L Z l₀ D M₀ a r bounded bR bl bC bM,
    closed recd L Z l₀ D M₀ a r bounded bR bl bC bM,recd.fails L Z l₀ D M₀ a r⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
