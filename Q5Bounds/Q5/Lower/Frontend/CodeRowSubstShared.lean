import Q5Bounds.Q5.Lower.Frontend.CodeRowTableAll
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableRules
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstRules

/-! # The shared scanner for the simultaneous substitution line

The free assignment is a vector of arbitrary internal length. Reading the
entry never requires expanding that vector into a list in the metatheory. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Logic.Special.Counter (Live shortRules)

theorem shared : Need fun Γ L σ => Trail.Stage.Shared Γ check σ L (2^237) := by
  intro n Γ f formula c d v x y z R l C M w u L Z l₀ D M₀ r b sr sl sc sm σ
  have out := u.output (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (r:=r) b sc
  exact Live.shared (μ:=.subst d v) shortRules u.scope u.paid out.1 out.2 u.data trivial

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
