import Q5Bounds.Q5.Lower.Frontend.CodeGroundFrame
import Q5Bounds.Q5.Lower.Frontend.CodeGreatestPositive
import Q5Bounds.Q5.Lower.Frontend.CodeStrongInduction

/-! # Using the registered laws for graph construction and numerical induction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundRules
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth ambient)
open Force (Pf K)

variable {n k d : Nat} {Γ : List (HF.Formula n)} {rs : List Rule}
  {P : HF.Formula (k+2)} {σ : Fin k → Fin n} {M : Fin n}

def graph (P : HF.Formula (k+2)) (a : k ≤ 8) (s : depth P ≤ 990) : List Rule :=
  [Rule.separate P (by omega) (s.trans (by decide)),
   Rule.separate (Greatest.envelope P) (by omega) (by rw [Greatest.depEnvelope]; omega)]

theorem Ready.greatest (h : Ready Γ rs) {a : k ≤ 8} {s : depth P ≤ 990}
    (i : graph P a s ⊆ rs) (mon : Pf Γ (Greatest.monotone P σ M) d) :
    Pf Γ (Greatest.existsGreatest P σ M) (d+330) := by
  have t := h.restrict i
  exact Greatest.derive a s (t _ (.head _)) (t _ (.tail _ (.head _))) mon

theorem Ready.positive (h : Ready Γ rs) {a : k ≤ 8} {s : depth P ≤ 990}
    (i : graph P a s ⊆ rs) (pos : Greatest.check true 1 P = true)
    (σ : Fin k → Fin n) (M : Fin n) :
    Pf Γ (Greatest.existsGreatest P σ M) (8 * depth P + 426) :=
  h.greatest i (Greatest.monotonicity s pos σ M)

/-- Immediate use before the rank hierarchy has been constructed.
Only the old slot assignments and the old facts are inputs. -/
theorem positiveOpened {ρ} (b : Supply GraphCollect.opened ρ Γ K d)
    (a : k ≤ 8) (s : depth P ≤ 990) (pos : Greatest.check true 1 P = true)
    (σ : Fin k → Fin n) (M : Fin n) :
    Source.Deduction GraphCollect.opened (ambient (Greatest.existsGreatest P σ M) ρ)
      K (max (2^253+4704) d + (8 * depth P + 426)) :=
  (opened (graph P a s)).run b
    ((ready (graph P a s) Γ).positive (List.Subset.refl _) pos σ M)

/-- The five-slot numerical Separation formula is also a ground
registration. The slot for its bounding set comes from the domain. -/
theorem Ready.strong (h : Ready Γ rs) {Q : HF.Formula 5} {τ : Fin 4 → Fin n}
    {s : depth (Strong.before Q) ≤ 1000} {X y : Fin n}
    (i : Rule.separate (Strong.before Q) (by decide) s ∈ rs)
    (step : Strong.Progressive Γ Q τ d) (env : Order.EqEnv Γ)
    (w : Strong.Domain Γ X) (t : Strong.Pf Γ (number y) 512) :
    Strong.Pf Γ (Strong.test Q τ y) (d+16384) :=
  step.induct env w s (h _ i) t

end Q5Bounds.Frontend.SetProof.GroundRules
end
