import Q5Bounds.Frontend.Core

/-! Lower ordinary proofs to explicit Hilbert derivations. -/
namespace Q5Bounds.Frontend

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus

namespace Hilbert

variable {F G : Ctx} {s : Kind} {Γ : Assumptions F} {c p q : Form F}

/-- The most recently added hypothesis is the right conjunct. -/
def pack : Assumptions F → Form F
  | [] => .truth
  | p :: Γ => (pack Γ).conj p

theorem pack_lift (Γ : Assumptions F) (s : Kind) :
    pack (liftHyps s Γ) = (pack Γ).weakenFree s := by
  induction Γ with
  | nil => rfl
  | cons p Γ ih =>
    change (pack (liftHyps s Γ)).conj (p.weakenFree s) = _
    rw [ih]
    rfl

theorem pack_subst (Γ : Assumptions F) (σ : Actual F G) :
    pack (Γ.map (fun a => a.substituteFree σ)) = (pack Γ).substituteFree σ := by
  induction Γ with
  | nil => rfl
  | cons p Γ ih =>
    rw [List.map_cons,pack,ih]
    rfl

abbrev ProofOf (p : Form F) := HilbertDerivation BaseTheory F p

def under (c : Form F) (d : ProofOf p) : ProofOf (c.imp p) :=
  .modus_ponens d (.logical_axiom (.weakening p c))

def app (a : ProofOf (c.imp p)) (f : ProofOf (c.imp (p.imp q))) :
    ProofOf (c.imp q) :=
  .modus_ponens a (.modus_ponens f (.logical_axiom (.implication_distribution c p q)))

def compose (a : ProofOf (c.imp p)) (f : ProofOf (p.imp q)) : ProofOf (c.imp q) :=
  app a (under c f)

/-- The child proof is used exactly once. First add the guard p,
then distribute, add the guard c and apply conjunction introduction. -/
def curry (d : ProofOf ((c.conj p).imp q)) : ProofOf (c.imp (p.imp q)) :=
  app (.logical_axiom (.conjunction_intro c p))
    (under c (.modus_ponens (under p d)
      (.logical_axiom (.implication_distribution p (c.conj p) q))))

def general {a : Form (s::F)} (d : ProofOf ((c.weakenFree s).imp a)) :
    ProofOf (c.imp (a.forallFreeTop s)) :=
  compose (.logical_axiom (.vacuous_forall s c))
    (.modus_ponens (.forall_generalization d)
      (.logical_axiom (.forall_distribution (σ := language) (free := F) s (c.weakenFree s) a)))
def castGoal (e : p = q) (t : ProofOf p) : ProofOf q := e ▸ t

def projection {F : Ctx} {Γ : Assumptions F} {p : Form F} :
    Ref Γ p → ProofOf ((pack Γ).imp p)
  | .here => .logical_axiom (.conjunction_elim_right _ _)
  | .there i => compose (.logical_axiom (.conjunction_elim_left _ _)) (projection i)

/-- Compile the open proof to one Hilbert implication. Each recursive
call uses its actual subproof once. -/
def emitOpen {F : Ctx} {Γ : Assumptions F} {p : Form F} :
    Proof Γ p → HilbertDerivation BaseTheory F ((pack Γ).imp p)
  | .hyp i => projection i
  | .logical ax => under _ (.logical_axiom ax)
  | .theory ax => under _ (.theory_axiom ax)
  | .mp f a => app (emitOpen a) (emitOpen f)
  | .intro b => curry (emitOpen b)
  | .allI (Γ := Δ) (s := i) (p := a) b =>
    general (castGoal (congrArg (fun c => c.imp a) (pack_lift Δ i)) (emitOpen b))
  | .subst (Γ := Δ) (p := a) σ b =>
    castGoal (congrArg (fun c => c.imp (a.substituteFree σ)) (pack_subst Δ σ).symm)
      (.free_substitution σ (emitOpen b))
  | .weaken b _ => compose (.logical_axiom (.conjunction_elim_left _ _)) (emitOpen b)
  | .strengthen (Γ := Δ) (s := i) (p := a) b =>
    .free_strengthening (sort := i)
      (castGoal (congrArg (fun c => c.imp (a.weakenFree i)) (pack_lift Δ i)) (emitOpen b))

end Hilbert

namespace Proof

variable {F : Ctx} {p : Form F}

/-- The only remaining antecedent after closing the assumptions is truth. -/
def emit (d : Proof [] p) : HilbertDerivation BaseTheory F p :=
  .modus_ponens (.logical_axiom .truth_intro) (Hilbert.emitOpen d)

end Proof
end Q5Bounds.Frontend
