import Q5Bounds.Foundation.Logic.FirstOrder.FreshVariable
import Q5Bounds.Frontend.Core

/-!
# Quantifiers and equality for explicit raw proofs

The ordinary rules take a body with one extra free slot. The variants
ending in `Bound` take a binder body as it occurs in the formula tree.
The context in existential elimination enforces the eigenvariable condition.
-/

namespace Q5Bounds.Frontend

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open Metatheory.Formula (forall_close)

variable {F : Ctx} {s : language.SortSymbol} {Γ : Assumptions F} {q : Form F}
  {p : Form (s :: F)} {b : Formula language [s] F} {x y z : Expr F s}

/-- Abstracting and then instantiating agrees with direct free substitution,
even when the free variable occurs below other quantifiers. -/
theorem plug (p : Form (s :: F)) (x : Expr F s) :
    p.abstractFreeTop.instantiateTop x = p.instantiateFreeTop x := by
  change (p.substituteMapped (VariableSubstitution.abstractBound s)
      VariableSubstitution.abstractFreeTop).substituteMapped
      (VariableSubstitution.instantiateTop x) VariableSubstitution.freeId =
    p.substituteMapped VariableSubstitution.boundId (VariableSubstitution.instantiateFreeTop x)
  rw [Formula.substituteMapped_comp]
  congr 1
  funext i v
  cases v <;> rfl

namespace Proof

def lift (s : language.SortSymbol) (d : Proof Γ q) : Proof (liftHyps s Γ) (q.weakenFree s) := by
  let σ : Actual F (s :: F) := VariableSubstitution.of_renaming (VariableRenaming.weaken s)
  have h : (fun a : Form F => a.substituteFree σ) = (fun a => a.weakenFree s) := by
    funext a
    exact Formula.substituteMapped_of_renaming (VariableRenaming.weaken s) a
  unfold liftHyps
  rw [← h, ← (show q.substituteFree σ = q.weakenFree s from congrFun h q)]
  exact subst σ d

def allIBound (body : Proof (liftHyps s Γ) (b.openBoundTop s)) :
    Proof Γ (.forallE s b) :=
  Formula.forallFreeTop_openBoundTop s b ▸ allI body

def allEBound (d : Proof Γ (.forallE s b)) (x : Expr F s) :
    Proof Γ (b.instantiateTop x) :=
  .mp (.logical (.forall_specialization s b x)) d

def allE (d : Proof Γ (p.forallFreeTop s)) (x : Expr F s) :
    Proof Γ (p.instantiateFreeTop x) :=
  plug p x ▸ allEBound d x

def exIBound (b : Formula language [s] F) (x : Expr F s)
    (d : Proof Γ (b.instantiateTop x)) : Proof Γ (.existsE s b) :=
  .mp (.logical (.exists_introduction s b x)) d

def exI (p : Form (s :: F)) (x : Expr F s) (d : Proof Γ (p.instantiateFreeTop x)) :
    Proof Γ (p.existsFreeTop s) :=
  exIBound p.abstractFreeTop x ((plug p x).symm ▸ d)

/-- The branch receives a new variable and its evidence. Its conclusion
must be an old formula lifted into the extended variable context. -/
def exE (d : Proof Γ (p.existsFreeTop s))
    (body : Proof (p :: liftHyps s Γ) (q.weakenFree s)) : Proof Γ q :=
  .mp (.mp (.logical (.exists_elimination s p q)) (.allI (.intro body))) d

def exEBound (d : Proof Γ (.existsE s b))
    (body : Proof (b.openBoundTop s :: liftHyps s Γ) (q.weakenFree s)) :
    Proof Γ q :=
  exE (p := b.openBoundTop s) ((Formula.existsFreeTop_openBoundTop s b).symm ▸ d) body

/-- Use a lifted universal at the fresh variable in any branch context. -/
def allEHere {Δ : Assumptions (s :: F)}
    (d : Proof Δ ((p.forallFreeTop s).weakenFree s)) : Proof Δ p :=
  Formula.instantiateTop_weakenFree_abstractFreeTop s p ▸
    allEBound (b := p.abstractFreeTop.weakenFree s)
      (by simpa [Formula.forallFreeTop] using d) (Term.newestFree s)

def exIHere {Δ : Assumptions (s :: F)} (d : Proof Δ p) :
    Proof Δ ((p.existsFreeTop s).weakenFree s) := by
  simpa [Formula.existsFreeTop] using (exIBound (p.abstractFreeTop.weakenFree s) (Term.newestFree s)
    ((Formula.instantiateTop_weakenFree_abstractFreeTop s p).symm ▸ d))

/-- Universally quantify all free variables in a proved formula. -/
def closeAll {G : Ctx} {a : Form G} (d : Proof [] a) : Proof [] (forall_close a) := by
  induction G with
  | nil => exact d
  | cons i G ih => exact ih (a := a.forallFreeTop i) (.allI d)

/-- Reopen the universally closed axioms one parameter at a time. -/
def openClose {G : Ctx} (p : Form G) (d : Proof [] (forall_close p)) : Proof [] p := by
  induction G with
  | nil => exact d
  | cons i G ih => exact allEHere (lift i (ih (p.forallFreeTop i) d))

/-- Instantiate all the parameters of a universally closed schema at once. -/
def instantiateClosed {G : Ctx} (p : Form G) (d : Proof [] (forall_close p)) (σ : Actual G F) :
    Proof [] (p.substituteFree σ) :=
  .subst σ (openClose p d)

def eqRefl (x : Expr F s) : Proof Γ (.equal x x) :=
  .logical (.equality_reflexivity x)

def eqSubstBound (e : Proof Γ (.equal x y)) (b : Formula language [s] F)
    (a : Proof Γ (b.instantiateTop x)) : Proof Γ (b.instantiateTop y) :=
  .mp (.mp (.logical (.equality_substitution s x y b)) e) a

def eqSubst (e : Proof Γ (.equal x y)) (p : Form (s :: F))
    (a : Proof Γ (p.instantiateFreeTop x)) : Proof Γ (p.instantiateFreeTop y) :=
  plug p y ▸ eqSubstBound e p.abstractFreeTop ((plug p x).symm ▸ a)

end Proof
end Q5Bounds.Frontend
