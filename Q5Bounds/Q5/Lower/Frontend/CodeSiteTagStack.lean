import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagUnwrap
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicData

/-! # A finite prefix of an actual assignment stack

Only the slots corresponding to bound variables constrain the assignment.
The tail can be any live object, including an older assignment.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open CodeInduction Row.Rejection
open Strong (Pf pad carry get extra)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {s : Fin 6 → Fin n} {g : Fin n → Fin m} {ρ : Fin k → Fin n} {G : HF.Formula 1}
  {U σ a z X Y Z W : Fin n} {Λ : List (HF.Formula 0)}

def Stack (Γ : List (HF.Formula n)) (U : Fin n) :
    {k : Nat} → Fin n → (Fin k → Fin n) → Prop
  | 0, _, _ => True
  | _+1, σ, ρ => ∃ τ, Pf Γ (.mem τ U) 0 ∧ Pf Γ (.mem (ρ 0) U) 0 ∧
      Pf Γ (ordered (ρ 0) τ σ) 0 ∧ Stack Γ U τ (ρ ∘ Fin.succ)

theorem Stack.map (u : Stack Γ U σ ρ) (e : Force.extend g Γ Δ) :
    Stack Δ (g U) (g σ) (g ∘ ρ) := by
  induction k generalizing σ with
  | zero => trivial
  | succ k ih =>
    rw [Stack] at u ⊢
    obtain ⟨τ,l,h,p,q⟩ := u
    have a := carry e p
    rw [Order.renameOrdered] at a
    exact ⟨g τ,carry e l,carry e h,a,ih q⟩

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
