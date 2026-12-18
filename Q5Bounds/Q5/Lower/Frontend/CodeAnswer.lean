import Q5Bounds.Q5.Lower.Frontend.CodeTuple
import Q5Bounds.Q5.Lower.Frontend.GenericZFDCPositive
import Q5Bounds.Q5.Lower.Frontend.Instantiate

namespace Q5Bounds.Frontend.CodeInduction.Answer
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive

open Source.Forcing.Realize.Critical

variable {F B : Ctx} {Γ : Assumptions F} {k d : Nat}

theorem afterLift (B : Ctx) (q : Form F) :
    Telescope.lift q B =
      q.substituteFree (VariableSubstitution.of_renaming (GraphKit.after B)) := by
  induction B with
  | nil =>
    change q = q.substituteMapped VariableSubstitution.boundId VariableSubstitution.freeId
    rw [Formula.substituteMapped_id]
  | cons i B ih =>
    rw [Telescope.lift,ih]
    let ρ : Actual F (B ++ F) := VariableSubstitution.of_renaming (GraphKit.after B)
    change (inst q ρ).renameMapped VariableRenaming.id (VariableRenaming.weaken i) = _
    rw [← Formula.substituteMapped_of_renaming (VariableRenaming.weaken i) (inst q ρ)]
    exact inst_subst q ρ (VariableSubstitution.of_renaming (VariableRenaming.weaken i))

theorem answer_rank : formulaRank conclusion ≤ 28 := by
  change max 0 (max 11 (max 0 (formulaRank (Uniform.atInput (Uniform.table MatrixEval.check))))) ≤ 28
  rw [Uniform.rank_atInput]
  exact max_le (by decide) (max_le (by decide) (max_le (by decide) Uniform.check_rank))

end Q5Bounds.Frontend.CodeInduction.Answer
