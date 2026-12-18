import Q5Bounds.Compiler.Types
import Q5Bounds.Frontend.Core

/-! The proof author gives no numerical annotations. We count the height
of a branch and the largest rank introduced on any branch. Substitution
and weakening need no new rank bound. The ambient assumptions are priced
when they are discharged. -/
namespace Q5Bounds.Frontend.Proof
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive

def rank {F : Ctx} {Γ : Assumptions F} {p : Form F} : Proof Γ p → Nat
  | .hyp _ => 0
  | .logical _ => formulaRank p
  | .theory (a := a) _ => formulaRank a
  | .mp f a => max (rank a) (rank f)
  | .intro b => max (rank b) (formulaRank p)
  | .allI b => max (rank b) (formulaRank p)
  | .subst _ b => rank b
  | .weaken b _ => rank b
  | .strengthen b => rank b

def height {F : Ctx} {Γ : Assumptions F} {p : Form F} : Proof Γ p → Nat
  | .hyp _ | .logical _ | .theory _ => 0
  | .mp f a => max (height a) (height f) + 1
  | .intro b => height b + 1
  | .allI b => height b + 1
  | .subst _ b => height b + 1
  | .weaken b _ => height b + 1
  | .strengthen b => height b + 1

def budget {F : Ctx} {p : Form F} (d : Proof [] p) :=
  2 * d.rank + 128 * (d.height + 1)

end Q5Bounds.Frontend.Proof
