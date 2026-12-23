import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryBase
import Q5Bounds.Q5.Lower.Frontend.CodeEquationForward

/-! # Closing a certificate for the image graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open Order.Compose (Goal done up)
variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n} {G : Fin n}

theorem goodOfTriples
    (h : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ p x y, Pf Δ (Certificate.tripleF (f G) p x y) 0 →
        Pf Δ (Atoms.Equation.sides (w.map f) (f G) p x y) (31*T)) :
    Pf Γ (Atoms.Equation.good w G) (31*T+100) := by
  let P := Certificate.tripleF G.succ.succ.succ 2 1 0
  have i := comp (comp (Order.Compose.up Γ) (Order.Compose.up _)) (Order.Compose.up _)
  have j := comp i (Force.addContext _ P)
  have k := h j 2 1 0 (get List.mem_cons_self)
  have a : Goal Γ (Atoms.Equation.good w G) (31*T+14) := (done k).imp.all.all.all
  exact pad (a ((Atoms.Equation.goodDepth w G).trans (by decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
