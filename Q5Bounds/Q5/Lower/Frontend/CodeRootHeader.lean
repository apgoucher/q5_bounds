import Q5Bounds.Q5.Lower.Frontend.CodeRootRead

namespace Q5Bounds.Frontend.CodeInduction.Root
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Item1SchemaChallenge (sig)

open MatrixEval (P Arg)
open MatrixEval.Limited (compile)

variable {F : Ctx} {B : SortContext sig} {Γ : Assumptions F}

def checked (β : Env B F) (L : Arg B) (ρ : Nat → Arg B) (p : P) :=
  plug β (compile L ρ p)

end Q5Bounds.Frontend.CodeInduction.Root
