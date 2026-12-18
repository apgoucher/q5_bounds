import Q5Bounds.Q5.Lower.Frontend.CodeRootInput
import Q5Bounds.Q5.Lower.Frontend.CodeRootHeader

/-! # A positive syntactic consequence of non-rejection

The five choices made here are terms built from the decomposition of
the input. The limit is chosen after these values are in scope. -/
namespace Q5Bounds.Frontend.CodeInduction.Root
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MatrixEval (P E Arg shift)
open MatrixEval.Limited (assign)
open Source (Deduction)

variable {F : Ctx} {Γ : Assumptions F} {d r : Nat}
    {i p h t a b z u : Num F}
def queried (L z : Num F) (q : P) : Form F :=
  checked (inputs L z) MatrixEval.Limited.top MatrixEval.registers q
end Q5Bounds.Frontend.CodeInduction.Root
