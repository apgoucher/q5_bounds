import Q5Bounds.Choice.AtomicConstruction
import Q5Bounds.Q5.Lower.BoundedForcing
import Q5Bounds.Q5.Lower.GraphWitness

noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line.Ground
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic

open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer

open GraphKit (depth depth_and depth_rename)

variable {r n : Nat}

private theorem depth_bound (φ : HF.Formula r) (p c d b : Fin n) (σ : Fin r → Fin n) :
    depth (Restricted.translate atomic φ p c d b σ) ≤ 86 + 4 * depth φ := by
  induction φ generalizing n with
  | bot => simp only [Restricted.translate,depth]; decide
  | eq =>
    rw [Restricted.translate,depth_rename,depth]
    decide +kernel
  | mem =>
    rw [Restricted.translate,depth_rename,depth]
    decide +kernel
  | imp φ ψ ih jh =>
    have lo := ih 0 c.succ d.succ b.succ (Fin.succ ∘ σ)
    have hi := jh 0 c.succ d.succ b.succ (Fin.succ ∘ σ)
    have short : depth (entry d.succ 0 p.succ) ≤ 86 := of_decide_eq_true rfl
    rw [Restricted.translate]
    simp only [depth]
    omega
  | all φ ih =>
    have lo := ih p.succ c.succ d.succ b.succ (Fin.cases 0 (Fin.succ ∘ σ))
    rw [Restricted.translate]
    simp only [depth]
    omega

end Q5Bounds.Frontend.CodeInduction.Line.Ground
end
