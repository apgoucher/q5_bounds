import Q5Bounds.Frontend.Binders
import Q5Bounds.Frontend.Logic
import Q5Bounds.Compiler.Heredity

/-!
# Class comprehension and induction in the intermediate language

Comprehension is available for every formula, with parameters of all three
sorts. The induction rule on hereditary names below is derived by instantiating
the class quantifier in the existing accessibility guard. The kernel's separate
PA induction schema remains restricted to the numerical language.
-/

namespace Q5Bounds.Frontend

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open private LaverWA0.ScopeArithmetic.substArith from Q5Bounds.Compiler.Calculus

variable {F G : Ctx} {s : Kind} {Γ : Assumptions F}

private abbrev v {s : Kind} {F : Ctx} : Expr (s :: F) s := .fvar .here

/-- Extend the parameters of a predicate, keeping its argument in slot zero. -/
def underParam (s : Kind) (P : Form (.raw :: F)) : Form (.raw :: s :: F) :=
  P.renameFree (VariableRenaming.lift (VariableRenaming.weaken s))

def belongs (x : Raw F) (C : Cls F) : Form F := .rel .belongs (.cons x (.cons C .nil))

/-- The class is a new parameter. The argument of the predicate is bound. -/
def classLaw (P : Form (.raw :: F)) : Form (.cls :: F) :=
  ((belongs v (.fvar (.there .here))).iff (underParam .cls P)).forallFreeTop Kind.raw

/-- Connect the parameterised law to the kernel's direct simultaneous binding. -/
theorem classLaw_formula (P : Form (.raw :: F)) :
    (classLaw P).existsFreeTop Kind.cls =
      Item1Comprehension.comprehension (σ := language) (N := Kind.raw) (S := Kind.cls)
        ⟨.belongs,rfl⟩ P := by
  unfold classLaw Item1Comprehension.comprehension
  simp only [underParam, Formula.renameFree, Renaming.free, Formula.rename,
    Formula.existsFreeTop, Formula.forallFreeTop, Formula.abstractFreeTop,
    Substitution.abstractFreeTop, Formula.substitute, Formula.substituteMapped,
    Item1Comprehension.bindings]
  rw [← Formula.substituteMapped_of_renaming _ P]
  simp only [Formula.substituteMapped_comp]
  congr 4
  · funext _ i; cases i
  · funext _ i; cases i <;> rfl

/-- All the literal members of the newest parameter satisfy P. -/
def children (P : Form (.raw :: F)) : Form (.raw :: F) :=
  ((member v (.fvar (.there .here))).imp (underParam .raw P)).forallFreeTop Kind.raw

def progressive (P : Form (.raw :: F)) : Form F :=
  ((children P).imp P).forallFreeTop Kind.raw

def hereditary (P : Form (.raw :: F)) : Form F :=
  ((RawAccessibleNames.guard v).imp P).forallFreeTop Kind.raw

theorem rename_forall (ρ : VariableRenaming F G) (P : Form (s::F)) :
    (P.forallFreeTop s).renameFree ρ =
      (P.renameFree (VariableRenaming.lift ρ)).forallFreeTop s := by
  change Formula.forallE s (P.abstractFreeTop.renameMapped (VariableRenaming.lift VariableRenaming.id) ρ) = _
  rw [VariableRenaming.lift_id]
  simp only [Formula.forallFreeTop, Formula.abstractFreeTop, Formula.renameFree, Renaming.free,
    Formula.rename, Substitution.abstractFreeTop, Formula.substitute]
  rw [← Formula.substituteMapped_of_renaming ρ,
      ← Formula.substituteMapped_of_renaming _ P,
      Formula.substituteMapped_comp, Formula.substituteMapped_comp]
  congr 2
  funext _ i
  cases i <;> rfl

theorem weaken_forall (t : Kind) (P : Form (s :: F)) :
    Formula.weakenFree (σ := language) t (P.forallFreeTop s) =
      Formula.forallFreeTop (σ := language) s
        (P.renameFree (VariableRenaming.lift (VariableRenaming.weaken t))) :=
  rename_forall (VariableRenaming.weaken t) P

private theorem children_weaken (t : Kind) (P : Form (.raw :: F)) :
    underParam t (children P) = children (underParam t P) := by
  unfold underParam children
  rw [rename_forall]
  change Formula.forallFreeTop (σ := language) Kind.raw ((member v (.fvar (.there .here))).imp
    ((underParam .raw P).renameFree (VariableRenaming.lift
      (VariableRenaming.lift (VariableRenaming.weaken t))))) = _
  simp only [underParam, Formula.renameFree, Renaming.free, Formula.rename, Formula.renameMapped_comp]
  congr 4
  funext _ i
  cases i <;> rfl

theorem progressive_weaken (t : Kind) (P : Form (.raw :: F)) :
    (progressive P).weakenFree t = progressive (underParam t P) := by
  unfold progressive
  rw [weaken_forall]
  change Formula.forallFreeTop (σ := language) Kind.raw
    ((underParam t (children P)).imp (underParam t P)) = _
  rw [children_weaken]

theorem hereditary_weaken (t : Kind) (P : Form (.raw :: F)) :
    (hereditary P).weakenFree t = hereditary (underParam t P) := by
  unfold hereditary
  rw [weaken_forall]
  rfl

theorem induction_weaken (t : Kind) (P : Form (.raw :: F)) :
    ((progressive P).imp (hereditary P)).weakenFree t =
      (progressive (underParam t P)).imp (hereditary (underParam t P)) :=
  congrArg₂ Formula.imp (progressive_weaken t P) (hereditary_weaken t P)

namespace Proof

/-- A comprehension instance in its original parameter context. -/
def classOf (P : Form (.raw :: F)) :
    Proof Γ ((classLaw P).existsFreeTop Kind.cls) := by
  have close := congrArg Metatheory.Formula.forall_close (classLaw_formula P)
  have ax : Proof [] (comprehension P) := .theory (.classOf P)
  exact useLemma (openClose _ (close.symm ▸ ax))

/-- Introduce one fresh class together with its universally quantified law. -/
def classCase (P : Form (.raw :: F)) {q : Form F}
    (body : Proof (classLaw P :: liftHyps .cls Γ) (q.weakenFree Kind.cls)) :
    Proof Γ q :=
  exE (p := classLaw P) (classOf P) body

variable {P : Form (.raw :: F)} {Δ : Assumptions (.cls :: F)}

def classAt (law : Proof Δ (classLaw P)) (x : Raw (.cls :: F)) :
    Proof Δ ((belongs x v).iff ((underParam .cls P).instantiateFreeTop x)) :=
  allE (p := (belongs v (.fvar (.there .here))).iff (underParam .cls P)) law x

def classIn (law : Proof Δ (classLaw P)) (x : Raw (.cls :: F))
    (d : Proof Δ ((underParam .cls P).instantiateFreeTop x)) : Proof Δ (belongs x v) :=
  (law.classAt x).backward.mp d

def classOut (law : Proof Δ (classLaw P)) (x : Raw (.cls :: F))
    (d : Proof Δ (belongs x v)) : Proof Δ ((underParam .cls P).instantiateFreeTop x) :=
  (law.classAt x).forward.mp d

/-- A class extensionally defined by a progressive formula is progressive.
Use the defining law first at every member of t and then at t itself. -/
def progressiveTransfer {Q : Form (.raw :: F)}
    (law : Proof Γ ((Q.iff P).forallFreeTop Kind.raw))
    (prog : Proof Γ (progressive P)) : Proof Γ (progressive Q) := by
  refine allI (p := (children Q).imp Q) (.intro ?_)
  have localLaw := allEHere (p := Q.iff P) ((law.lift .raw).weaken (children Q))
  have localStep := allEHere (p := (children P).imp P) ((prog.lift .raw).weaken (children Q))
  refine localLaw.backward.mp (localStep.mp ?_)
  have pair : Proof (children Q :: liftHyps .raw Γ)
      (((underParam .raw Q).iff (underParam .raw P)).forallFreeTop Kind.raw) :=
    (weaken_forall .raw (Q.iff P)) ▸ ((law.lift .raw).weaken (children Q))
  let rel : Form (.raw :: .raw :: F) := member v (.fvar (.there .here))
  refine allI (p := rel.imp (underParam .raw P)) (.intro ?_)
  have atMember := allEHere (p := (underParam .raw Q).iff (underParam .raw P))
    ((pair.lift .raw).weaken rel)
  exact atMember.forward.mp ((allEHere (p := rel.imp (underParam .raw Q))
    (.hyp (.there .here))).mp (.hyp .here))

/-- Instantiate the guard at the class defined by P. The class argument
is the eigenvariable from comprehension, so the final formula can be
exported to the original scope. -/
def hereditaryInduction (P : Form (.raw :: F)) :
    Proof Γ ((progressive P).imp (hereditary P)) := by
  refine classCase P ((induction_weaken .cls P).symm ▸ .intro ?_)
  let Q : Form (.raw :: .cls :: F) := belongs v (.fvar (.there .here))
  let A := underParam .cls P
  let Ξ := progressive A :: classLaw P :: liftHyps .cls Γ
  have law : Proof Ξ ((Q.iff A).forallFreeTop Kind.raw) := .hyp (.there .here)
  have prog : Proof Ξ (progressive Q) := progressiveTransfer law (.hyp .here)
  let h : Form (.raw :: .cls :: F) := RawAccessibleNames.guard v
  refine allI (p := h.imp A) (.intro ?_)
  have atName := allEHere (p := Q.iff A) ((law.lift .raw).weaken h)
  refine atName.forward.mp ?_
  have guardProof : Proof (h :: liftHyps .raw Ξ) h := .hyp .here
  unfold h RawAccessibleNames.guard at guardProof
  exact (guardProof.allE (.fvar (.there .here))).mp ((prog.lift .raw).weaken h)

end Proof

abbrev numZero : Expr F .num := .app (σ := language) .zero .nil
abbrev numSucc (n : Expr F .num) : Expr F .num :=
  .app (σ := language) .succ (.cons n .nil)

/-- Replace the newest number n by its successor, leaving parameters alone. -/
def atSuccessor (p : Form (.num :: F)) : Form (.num :: F) :=
  p.substituteFree (VariableSubstitution.cons (numSucc v) (fun i => .fvar (.there i)))

open private LaverWA0.ScopeArithmetic.stepSub from Q5Bounds.Compiler.Calculus

private theorem abstract_atSuccessor (p : Form (.num :: F)) :
    (atSuccessor p).abstractFreeTop = p.abstractFreeTop.substitute LaverWA0.ScopeArithmetic.stepSub := by
  simp only [atSuccessor, Formula.abstractFreeTop, Formula.substituteFree,
    Substitution.abstractFreeTop, Substitution.free_map, LaverWA0.ScopeArithmetic.stepSub,
    Formula.substitute, Formula.substituteMapped_comp]
  congr 1
  all_goals funext _ i
  all_goals cases i <;> rfl

/-- Use the numerical induction leaf with a base proof and an open step
proof. The step has the induction hypothesis in the newest assumption
slot and the number variable in the newest parameter slot. -/
def Proof.paInduction (p : Form (.num :: F)) (params : ∀ s ∈ F, s = Kind.num)
    (arith : Arithmetic p) (base : Proof Γ (p.instantiateFreeTop numZero))
    (step : Proof (p :: liftHyps .num Γ) (atSuccessor p)) :
    Proof Γ (p.forallFreeTop Kind.num) := by
  have supported : Arithmetic p.abstractFreeTop :=
    (LaverWA0.ScopeArithmetic.substArith (G := F) p (VariableSubstitution.abstractBound (σ := language) Kind.num)
      (VariableSubstitution.abstractFreeTop (σ := language) (sort := Kind.num) (free := F) (bound := []))).mpr arith
  let ax := ScopeArithmetic.PA.induction p.abstractFreeTop params supported
  have inductionRule : Proof Γ (ScopeArithmetic.inductionFormula p.abstractFreeTop) :=
    Proof.useLemma (Proof.openClose _ (.theory (ScopeArithmetic.numberLeaf ax)))
  have steps : Proof Γ ((p.imp (atSuccessor p)).forallFreeTop Kind.num) :=
    .allI (.intro step)
  change Proof Γ (.forallE .num (p.abstractFreeTop.imp (atSuccessor p).abstractFreeTop)) at steps
  have boundStep := congrArg (fun a => Formula.forallE (σ := language) Kind.num (p.abstractFreeTop.imp a))
    (abstract_atSuccessor p)
  exact inductionRule.mp (.andI ((plug p numZero).symm ▸ base) (Eq.ndrec (motive := Proof Γ) steps boundStep))

end Q5Bounds.Frontend
