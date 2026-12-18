import Q5Bounds.Q5.Lower.Frontend.Uniform
import Q5Bounds.Q5.Lower.Frontend.CodeRootRead

/-! Substitution at the input of a bounded verifier. The variables of
a test are its limit, proposed output and input. In the rejection branch
the last two slots both receive the input. -/
namespace Q5Bounds.Frontend.CodeInduction.Root
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Source (Deduction)
open Uniform (inputScope)
open private Q5Bounds.Frontend.Uniform.atOutput Q5Bounds.Frontend.Uniform.underSetup
  from Q5Bounds.Q5.Lower.Frontend.Uniform

variable {F : Ctx}

def inputs (L z : Num F) : Env [N,N,N] F :=
  extendAt (extendAt (extendAt (B := []) VariableSubstitution.empty z) z) L

private theorem under (t : Uniform.Table) (G : Ctx)
    (β : VariableSubstitution language [.num,.num,.num] [] F)
    (σ : Actual G F) :
    (Q5Bounds.Frontend.Uniform.underSetup t G).substituteMapped β σ =
      t.substituteMapped β VariableSubstitution.empty := by
  induction G with
  | nil =>
    have e : @σ = @VariableSubstitution.empty language [] F := by funext _ i; cases i
    rw [e]; rfl
  | cons i G ih =>
    simp only [Q5Bounds.Frontend.Uniform.underSetup,VariableRenaming.lift_id]
    erw [← Formula.substituteMapped_of_renaming]
    erw [Formula.substituteMapped_comp]
    exact ih _

end Q5Bounds.Frontend.CodeInduction.Root
