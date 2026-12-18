import Q5Bounds.Foundation.Logic.FirstOrder.Derivation.Core
import Q5Bounds.Compiler.Calculus

/-! Intrinsically typed proof terms for the raw calculus. A reference is a
position, so projection from an assumption list needs no decision procedure
for formula equality. -/
namespace Q5Bounds.Frontend
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus

abbrev BaseTheory := WithComprehension ScopeArithmetic.PA

inductive Ref {F : Ctx} : Assumptions F → Form F → Type where
  | here {Γ p} : Ref (p :: Γ) p
  | there {Γ p q} (i : Ref Γ p) : Ref (q :: Γ) p

inductive Proof : {F : Ctx} → Assumptions F → Form F → Type where
  | hyp {F} {Γ : Assumptions F} {p} (i : Ref Γ p) : Proof Γ p
  | logical {F} {Γ : Assumptions F} {p}
      (ax : HilbertBaseAxiom language p) : Proof Γ p
  | theory {F} {Γ : Assumptions F} {a}
      (ax : BaseTheory a) : Proof Γ (.fromSentence a)
  | mp {F} {Γ : Assumptions F} {p q : Form F}
      (f : Proof Γ (p.imp q)) (a : Proof Γ p) : Proof Γ q
  | intro {F} {Γ : Assumptions F} {p q : Form F}
      (body : Proof (p :: Γ) q) : Proof Γ (p.imp q)
  | allI {F s} {Γ : Assumptions F} {p : Form (s :: F)}
      (body : Proof (liftHyps s Γ) p) : Proof Γ (p.forallFreeTop s)
  | subst {F G} {Γ : Assumptions F} {p} (σ : Actual F G) (d : Proof Γ p) :
      Proof (Γ.map (fun a => a.substituteFree σ)) (p.substituteFree σ)
  | weaken {F} {Γ : Assumptions F} {p} (d : Proof Γ p) (q : Form F) : Proof (q :: Γ) p
  | strengthen {F s} {Γ : Assumptions F} {p : Form F}
      (d : Proof (liftHyps s Γ) (p.weakenFree s)) : Proof Γ p

end Q5Bounds.Frontend
