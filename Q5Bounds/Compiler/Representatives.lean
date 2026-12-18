import Q5Bounds.Compiler.Terminal

/-! # Extensional membership via a literal representative -/

namespace LaverWA0.RawMemberRepresentative
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus

open RawEventualHeredity (relation)

/-- The public membership formula itself, used on arbitrary free operands. -/
def quotientMember {F : Ctx} (u a : Raw F) : Form F :=
  (RawBisimulation.membershipPattern relation).substitute (.map
    (VariableSubstitution.cons u (VariableSubstitution.cons a VariableSubstitution.empty)) VariableSubstitution.empty)

end LaverWA0.RawMemberRepresentative
