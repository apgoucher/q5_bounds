import Q5Bounds.Compiler.Alignment

namespace LaverWA0.MoveStructuralCutTransport

open MoveInheritedReserve (Profile)

/-- Each leaf has its ordinary instruction profile. A cut is evaluated
by reserving the right body before computing the left body's cost. -/
inductive Program where
  | block (p : Profile)
  | cut (left right : Program)
  | split (length : Nat) (child : Program)

def Program.need (s : Nat → Nat → Nat) : Program → Nat → Nat
  | .block p, J => p.need s J
  | .split length child, J => MoveInheritedReserve.splitNeed (s (2^J)) (child.need s) J length
  | .cut left right, J =>
    let saved := max J (right.need s J)
    max (saved+2) (left.need s (saved+1)+1)

end LaverWA0.MoveStructuralCutTransport

namespace LaverWA0.MoveFundedCutRows

open MoveStructuralCutTransport (Program)

/-- The split pays for shifting the working coordinates above the saved budget. -/
def budget (left right : Program) : Program := .cut (.split 1 left) right

end LaverWA0.MoveFundedCutRows
