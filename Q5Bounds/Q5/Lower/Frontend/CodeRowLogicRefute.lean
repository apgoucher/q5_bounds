import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryRefute

/-! # Excluding a failed logical-axiom pattern on the scanned proof line

The malformed line test contains both the pattern comparison and
the check of its annotation. A failure of that conjunction gives
the right disjunct of the rule-or-logic test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0
open Strong (Pf)
open MatrixEval.RejectPath

theorem Trail.logicLocal : Trail.Local badLogic := by unfold Trail.Local; decide +kernel

namespace Probe

theorem contradictLogic (scan : Shared) {n : Nat} {Γ : List (HF.Formula n)}
    {f : Fin 17 → Fin n} (hf : Force.extend f seeded Γ)
    (bad : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ L Z l D M,
      Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
      LineData Δ (g (f 12)) (g (f 16)) (g (f 7)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
      Pf Δ (Probe.bad badLogic L Z (g (f 12)) l D M (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)))
        (2^239)) :
    Pf Γ .bot (2^242) := by
  have t : Expand badLogic badLine 2 := Expand.right badRule badLogic
  have c : Expand badLogic unannotated 15 := t.chain (Expand.left badLine badVacuity)
  exact contradictLocal scan Trail.logicLocal c (by decide) hf bad

end Probe
end Q5Bounds.Frontend.SetProof.Row.Rejection
end
