import Q5Bounds.Compiler.Compactness
import Q5Bounds.Foundation.Logic.FirstOrder.Derivation.Substitution.Basic
import Q5Bounds.Foundation.Logic.FirstOrder.Derivation.Substitution.Semantics
import Q5Bounds.Foundation.Logic.Theory
import Q5Bounds.Foundation.Logic.Theory.Basic
import Q5Bounds.Theory.Arithmetic

/-! Syntax for the scoped intermediate rules. The book K records
declarations, smallness and graph information. The ordinary formula
hypotheses are kept in Γ. -/

namespace LaverWA0.ScopeCalculus

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness
abbrev Ctx := SortContext language
abbrev Expr (F : Ctx) (s : Kind) := FirstOrder.Term language [] F s
abbrev Raw (F : Ctx) := Expr F .raw
abbrev Cls (F : Ctx) := Expr F .cls
abbrev Form (F : Ctx) := OpenFormula language F
abbrev Desc (F : Ctx) := Formula language [.raw] F
abbrev BinaryDesc (F : Ctx) := Formula language [.raw,.raw] F

def below {F} (x c : Raw F) : Form F := .rel .below (.cons x (.cons c .nil))
def member {F} (x c : Raw F) : Form F := .rel .member (.cons x (.cons c .nil))
def edge {F} (g : Cls F) (x y : Raw F) : Form F := .rel .graphAt (.cons g (.cons x (.cons y .nil)))

/-- The primitive change of sort is available under both logical binders and
free parameters, before the numerical argument has a value. -/
def nu {B F : Ctx} (n : FirstOrder.Term language B F .num) : FirstOrder.Term language B F .raw :=
  .app (σ := language) .numeralName (.cons n .nil)

/-- Strict numerical order in the language with successor and addition. -/
def numLess {F} (m n : Expr F .num) : Form F :=
  ((Formula.equal (.app (σ := language) .add (.cons (m.weakenFree Kind.num)
    (.cons (.app (σ := language) .succ (.cons (.fvar .here) .nil)) .nil))) (n.weakenFree Kind.num)).existsFreeTop Kind.num)

def numeralMembers {F} (x : Raw F) (n : Expr F .num) : Form F :=
  ((Formula.equal (x.weakenFree Kind.num) (nu (.fvar .here))).conj
    (numLess (.fvar .here) (n.weakenFree Kind.num))).existsFreeTop Kind.num

/- Every raw or class parameter of a transport/pull pattern must be
accounted for. Numerical arithmetic is rigid. Special cutoffs and the
distinguished graph cannot be accessed through constants. The term ν(t)
depends only on its numerical argument, which travels unchanged. -/
mutual
  def transparentTerm {B F : Ctx} {s : Kind} : FirstOrder.Term language B F s → Bool
    | .bvar _ | .fvar _ => true
    | .app f args => match f with
      | .graph | .cutoff _ => false
      | _ => transparentArgs args
  def transparentArgs {B F : Ctx} {ss : Ctx} : Arguments language B F ss → Bool
    | .nil => true
    | .cons a rest => transparentTerm a && transparentArgs rest
end

abbrev Actual (K F : Ctx) := VariableSubstitution language K [] F

inductive Record (F : Ctx) where
  | outer (c : Raw F)
  | pathCut (c : Raw F)
  | declaration (c : Raw F) (body : Desc F)
  | small (x c : Raw F)
  | graph (g : Cls F) (x y : Raw F)
  | total (g : Cls F) (c : Raw F)
  | fixes (g : Cls F) (c : Raw F)
  | registered (c : Raw F) (r : BinaryDesc F)

abbrev Book (F : Ctx) := List (Record F)
abbrev Assumptions (F : Ctx) := List (Form F)

/-- Both declared sets and fresh path nodes can serve as cutoffs. The
separate outer privilege is still required at a pull or collection request. -/
inductive ActiveCut {F} (K : Book F) (c : Raw F) : Prop where
  | declaration {D} (registered : Record.declaration c D ∈ K)
  | outer (registered : Record.outer c ∈ K)
  | path (registered : Record.pathCut c ∈ K)

def Record.rename {F G : Ctx} (r : VariableRenaming F G) : Record F → Record G
  | .outer c => .outer (c.renameFree r)
  | .pathCut c => .pathCut (c.renameFree r)
  | .declaration c p => .declaration (c.renameFree r) (p.renameFree r)
  | .small x c => .small (x.renameFree r) (c.renameFree r)
  | .graph g x y => .graph (g.renameFree r) (x.renameFree r) (y.renameFree r)
  | .total g c => .total (g.renameFree r) (c.renameFree r)
  | .fixes g c => .fixes (g.renameFree r) (c.renameFree r)
  | .registered c r₀ => .registered (c.renameFree r) (r₀.renameFree r)

def liftBook {F} (s : Kind) (K : Book F) : Book (s :: F) :=
  K.map (Record.rename (VariableRenaming.weaken s))
def liftHyps {F} (s : Kind) (Γ : Assumptions F) : Assumptions (s :: F) :=
  Γ.map (fun p => p.weakenFree s)
private abbrev fresh {F s} : Expr (s::F) s := .fvar .here

/-- The descriptor and the registered binary relations have the *old*
parameter scope. Their new record stores the simultaneous weakening. -/
def declare {F} (K : Book F) (a : Raw F) (D : Desc F) (rs : List (BinaryDesc F)) :
    Book (.raw::F) :=
  .declaration fresh (D.weakenFree Kind.raw) ::
  .small (a.weakenFree Kind.raw) fresh ::
  rs.map (fun R => .registered fresh (R.weakenFree Kind.raw)) ++ liftBook .raw K

abbrev inst {F A : Ctx} (p : Form A) (σ : Actual A F) := p.substituteFree σ

/-- The ordinary kernel has two kinds of nonlogical leaf. The selected
numerical axioms have only number quantifiers, numerical equality and
arithmetic function symbols. Class comprehension admits every formula of
the three-sorted language with arbitrary parameters. -/
abbrev Arithmetic {B F : Ctx} (a : Formula language B F) :=
  Item1ComparisonEvidence.Supported (· = Kind.num) (fun _ => False) a

inductive WithComprehension (arithmetic : Theory language) : Theory language where
  | number {s : Sentence language} (selected : arithmetic s) (supported : Arithmetic s) :
      WithComprehension arithmetic s
  | classOf {F} (a : Form (.raw :: F)) : WithComprehension arithmetic (comprehension a)

/-- An ambient class has no Localized constructor. Every occurrence of an
actual raw parameter carries the certificate for that precise term and cutoff. -/
inductive Localized {F : Ctx} (K : Book F) (c : Raw F) : {s : Kind} → Expr F s → Prop where
  | number (n : Expr F .num) : Localized K c n
  | marked (x : Raw F) (h : Record.small x c ∈ K) : Localized K c x

abbrev Anchored {F A : Ctx} (K : Book F) (c : Raw F) (σ : Actual A F) :=
  ∀ {s : Kind} (i : Variable A s), Localized K c (σ i)

abbrev pullNext {F A : Ctx} (p : Form (.raw::A)) (σ : Actual A F) :=
  inst p (VariableSubstitution.liftFree Kind.raw σ)

/-- v is the newest bound variable of a registered B(u,v). Opening the
family at u leaves the fresh witness v in the newest free slot; all the
other free parameters retain the declaration's assignment. -/
def atWitness {F} (B : BinaryDesc F) (u : Raw F) : Form (.raw :: F) :=
  B.substitute (.map (VariableSubstitution.cons fresh
    (VariableSubstitution.cons (u.weakenFree Kind.raw) VariableSubstitution.empty))
    (fun old => .fvar (.there old)))

def someWitness {F} (B : BinaryDesc F) (u : Raw F) : Form F :=
  (atWitness B u).existsFreeTop Kind.raw

def smallWitness {F} (c : Raw F) (B : BinaryDesc F) (u : Raw F) : Form F :=
  ((below fresh (c.weakenFree Kind.raw)).conj (atWitness B u)).existsFreeTop Kind.raw

def collectSequent {F} (c : Raw F) (B : BinaryDesc F) (u : Raw F) : Form F :=
  ((below u c).conj (someWitness B u)).imp (smallWitness c B u)

end LaverWA0.ScopeCalculus

namespace LaverWA0.ScopeTransfer
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness (Kind language Model)

open ScopeCalculus (Actual Ctx)

def slots : Nat → Ctx
  | 0 => []
  | n+1 => .raw :: slots n

def slot : (n : Nat) → Fin n → Variable (slots n) Kind.raw
  | 0 => Fin.elim0
  | n+1 => Fin.cases .here (fun i => .there (slot n i))

def actuals {F : Ctx} : (n : Nat) → (Fin n → ScopeCalculus.Raw F) → Actual (slots n) F
  | 0, _ => fun v => nomatch v
  | n+1, x => VariableSubstitution.cons (x 0) (actuals n (x ∘ Fin.succ))

theorem lookup {F} (n) (x : Fin n → ScopeCalculus.Raw F) (i : Fin n) :
    actuals n x (slot n i) = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih => exact Fin.cases rfl (fun j => ih _ j) i

end LaverWA0.ScopeTransfer

/-! Raw numeral names under arbitrary assignments. A numerical name in the
finite-table evaluator carries the integer itself and uses no table positions. -/
namespace LaverWA0.ScopeNumerals
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus

/-- The less-than formula has its internal arithmetic meaning even in a
Henkin model whose number sort is nonstandard. -/
def Less (M : Model) (m n : M.Carrier .num) : Prop :=
  ∃ k : M.Carrier .num, M.funcInterp .add (.cons m
    (.cons (M.funcInterp .succ (.cons k .nil)) .nil)) = n

theorem less_spec {M : Model} {F} (η : Env M [] F) (m n : Expr F .num) :
    (numLess m n).satisfies η ↔ Less M (m.eval η) (n.eval η) := by
  apply (Formula.satisfies_existsFreeTop η _).trans
  apply exists_congr
  intro k
  change (M.funcInterp .add (.cons ((m.weakenFree Kind.num).eval (η.pushFree k))
    (.cons (M.funcInterp .succ (.cons k .nil)) .nil)) = (n.weakenFree Kind.num).eval (η.pushFree k)) ↔ _
  simp only [Term.eval_weakenFree]

end LaverWA0.ScopeNumerals

/-! Numerical PA in the scoped source. Its induction instances have only
number parameters and numerical arithmetic subformulas. Standardness of the
number sort is used in the finite-table validation, after the proof is fixed. -/
namespace LaverWA0.ScopeArithmetic
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus

private abbrev Num (B F : Ctx) := FirstOrder.Term language B F .num
private abbrev zero {B F} : Num B F := .app (σ := language) .zero .nil
private abbrev succ {B F} (x : Num B F) : Num B F := .app (σ := language) .succ (.cons x .nil)
private abbrev add {B F} (x y : Num B F) : Num B F :=
  .app (σ := language) .add (.cons x (.cons y .nil))
private abbrev mul {B F} (x y : Num B F) : Num B F :=
  .app (σ := language) .mul (.cons x (.cons y .nil))
private abbrev x {B F} : Num (.num::B) F := .bvar .here
private abbrev y {B F} : Num (.num::.num::B) F := .bvar (.there .here)
private abbrev allN {B F} (p : Formula language (.num::B) F) : Formula language B F := .forallE .num p

private def stepSub {F} : Substitution language [.num] F [.num] F :=
  .map (VariableSubstitution.cons (succ x) VariableSubstitution.empty) VariableSubstitution.freeId

def inductionFormula {F} (p : Formula language [.num] F) : Form F :=
  ((p.instantiateTop zero).conj (allN (p.imp (p.substitute stepSub)))).imp (allN p)

inductive PA : Theory language where
  | nonzero : PA (allN (.neg (.equal (succ x) zero)))
  | injective : PA (allN (allN ((Formula.equal (succ y) (succ x)).imp (.equal y x))))
  | predecessor : PA (allN ((Formula.equal x zero).disj (.existsE .num (.equal y (succ x)))))
  | addZero : PA (allN (.equal (add x zero) x))
  | addSucc : PA (allN (allN (.equal (add y (succ x)) (succ (add y x)))))
  | mulZero : PA (allN (.equal (mul x zero) zero))
  | mulSucc : PA (allN (allN (.equal (mul y (succ x)) (add (mul y x) y))))
  | induction {F} (p : Formula language [.num] F) (parameters : ∀ s ∈ F, s = Kind.num)
      (arithmetic : Arithmetic p) : PA (Metatheory.Formula.forall_close (inductionFormula p))

private theorem substArith {B F C G : Ctx} (p : Formula language B F)
    (b : VariableSubstitution language B C G) (f : VariableSubstitution language F C G) :
    Arithmetic (p.substituteMapped b f) ↔ Arithmetic p := by
  induction p generalizing C G with
  | truth | falsum | rel | equal => exact Iff.rfl
  | neg _ ih => exact ih _ _
  | imp _ _ ih jh | iff _ _ ih jh | conj _ _ ih jh | disj _ _ ih jh =>
      exact and_congr (ih _ _) (jh _ _)
  | forallE _ _ ih | existsE _ _ ih => exact and_congr Iff.rfl (ih _ _)

private theorem allArith {F} {p : Form (.num::F)} (h : Arithmetic p) :
    Arithmetic (p.forallFreeTop .num) :=
  ⟨rfl,(substArith p _ _).mpr h⟩

private theorem closeArith {F} (p : Form F) (params : ∀ s ∈ F, s = Kind.num)
    (h : Arithmetic p) : Arithmetic (Metatheory.Formula.forall_close p) := by
  induction F with
  | nil => exact h
  | cons s F ih =>
    obtain rfl := params s (List.Mem.head _)
    exact ih _ (fun t ht => params t (.tail _ ht)) (allArith h)

/-- Every numerical PA schema enters the exact arithmetic interface of
the ordinary kernel, including the closure of each induction instance. -/
theorem supported {p} (h : PA p) : Arithmetic p := by
  cases h with
  | induction p ps ar =>
    apply closeArith _ ps
    exact ⟨⟨(substArith p _ _).mpr ar,⟨rfl,ar,(substArith p _ _).mpr ar⟩⟩,rfl,ar⟩
  | _ => repeat' first | exact rfl | apply And.intro

theorem numberLeaf {p} (h : PA p) : WithComprehension PA p := .number h (supported h)

private theorem closeTrue {M : Model} {F} (p : Form F) (h : ∀ η : Env M [] F, p.satisfies η) :
    (Metatheory.Formula.forall_close p).TrueIn M := by
  induction F with
  | nil => exact h Env.empty
  | cons s F ih =>
    exact ih _ fun η => (Formula.satisfies_forallFreeTop η p).mpr fun n => h (η.pushFree n)

/-- Induction is valid whenever iteration of zero and successor covers the
number sort, independently of the other two sorts and their relations. -/
theorem induction_standard {M : Model} (v : Nat → M.Carrier .num)
    (onto : Function.Surjective v) (start : v 0 = M.funcInterp .zero .nil)
    (advance : ∀ n, v (n+1) = M.funcInterp .succ (.cons (v n) .nil))
    {F} (p : Formula language [.num] F) :
    (Metatheory.Formula.forall_close (inductionFormula p)).TrueIn M := by
  apply closeTrue
  rintro η ⟨base,step⟩ x
  obtain ⟨n,rfl⟩ := onto x
  induction n with
  | zero => rw [start]; exact (Formula.satisfies_instantiateTop η zero p).mp base
  | succ n ih =>
    have next := (Formula.satisfies_substitute (@Env.pushBound language M [] F .num η (v n)) stepSub p).mp (step _ ih)
    have same : (@Env.pushBound language M [] F .num η (v n)).pullback stepSub =
        @Env.pushBound language M [] F .num η (v (n+1)) := by
      apply Env.ext
      · intro _ i; cases i with
        | here => exact (advance n).symm
        | there i => cases i
      · intro _ _; rfl
    exact same ▸ next


end LaverWA0.ScopeArithmetic
