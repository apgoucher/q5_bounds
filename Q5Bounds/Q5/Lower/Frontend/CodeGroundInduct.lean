import Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyGround

/-! # Closing membership induction before opening the forcing graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundRules
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open GraphKit (depth ambient)
open Line.Ground (inductionF)
open Source (Deduction)
open Source.Forcing.Realize.Critical (context)
open Foundation.RawInduction

variable {n d : Nat}

private theorem closeAt {p : HF.Formula n} (sm : depth p + n ≤ bound + 40)
    (u : available p d) :
    Deduction context (ambient (Foundation.close p) Fin.elim0) (2^255) (d+2*n) := by
  induction n generalizing d with
  | zero =>
    have a := u Hierarchy.laws (by decide) (by decide) (by decide +kernel) Fin.elim0
    have eq : vec (Fin.elim0 : Fin 0 → Foundation.RawInduction.Id Uniform.inputScope) =
      Fin.elim0 := funext fun i => i.elim0
    rw [eq, Line.read_ambient] at a
    exact a
  | succ n ih =>
    have b := ih (p:=.all p) (by rw [depth]; omega) (bindOne (by omega) u)
    exact b.enlarge le_rfl (by omega)

/-- The coefficient of the arity is two, including when all parameters
are bound in the original setup before opening either graph witness. -/
theorem inductionAt (P : HF.Formula (n+1)) (a : n ≤ 32) (s : depth P ≤ 2^251) :
    Deduction context (ambient (Foundation.close (inductionF P)) Fin.elim0)
      (2^255) (2^253 + 4636 + 2*n) := by
  have u : available (inductionF P) (A+540) := by
    intro F Δ l h f g t σ
    exact openInduction s (h.enlarge le_rfl (by omega)) (by omega) (by omega) σ
  have b : depth (inductionF P) + n ≤ bound + 40 := by
    rw [Line.Ground.depth_induction,bound]
    omega
  exact closeAt b u

end Q5Bounds.Frontend.SetProof.GroundRules
end
