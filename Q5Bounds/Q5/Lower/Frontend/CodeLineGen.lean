import Q5Bounds.Q5.Lower.Frontend.CodeInduction
import Q5Bounds.Q5.Lower.Frontend.CodeLineApply
import Q5Bounds.Q5.Lower.Frontend.Costed
import Q5Bounds.Q5.Lower.Frontend.Domain

noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open RawAccessibleNames (guard)

open Source (Deduction)
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

namespace Gen

def every (p q : Form (.raw :: F)) : Form F :=
  ((guard top).imp (p.imp q)).forallFreeTop Kind.raw

private theorem close {p q : Form (.raw :: F)} (room : formulaRank (every p q) ≤ k)
    (h : Deduction (p :: guard top :: liftHyps .raw Γ) q k d) :
    Deduction Γ (every p q) k (d+3) := by
  apply h.intro.intro.allI.enlarge _ le_rfl
  simp only [every,Proof.formulaRank_all,formulaRank] at room ⊢
  omega

private theorem wk (s : Kind) (p : Form F) :
    p.weakenFree s = inst p (VariableSubstitution.of_renaming (VariableRenaming.weaken s)) :=
  (Formula.substituteMapped_of_renaming (sourceFree := F) (targetFree := s :: F)
    (VariableRenaming.weaken s) p).symm

private theorem wkTerm (s : Kind) (u : Raw F) :
    send (VariableSubstitution.of_renaming (VariableRenaming.weaken s)) u = u.weakenFree s :=
  Term.substituteMapped_of_renaming (sourceFree := F) (targetFree := s :: F)
    (VariableRenaming.weaken s) u

private theorem wkGuard (s : Kind) (u : Raw F) :
    (guard u).weakenFree s = guard (u.weakenFree s) := by
  rw [wk,subst_guard]
  exact congrArg guard (wkTerm s u)

end Gen

end Q5Bounds.Frontend.CodeInduction.Line
end
