import Q5Bounds.Compiler.Compactness
import Q5Bounds.Theory.Arithmetic

/-! # Numerical translation and its standard interpretation -/

namespace LaverWA0.NumericalEndpoint

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig fullModel)
open Item1IntrinsicQuantified (N)
open CutoffCompactness

private abbrev sourceKind := Item1StructuralExample.SortName

def liftKind : sourceKind → Kind
  | .num => .num
  | .set => .cls

private abbrev Ctx (F : SortContext sig) := F.map liftKind

private def var {F : SortContext sig} {t : sourceKind} :
    Variable F t → Variable (Ctx F) (liftKind t)
  | .here => .here
  | .there i => .there (var i)

private def term {B F : SortContext sig} {t : sourceKind} :
    FirstOrder.Term sig B F t → FirstOrder.Term language (Ctx B) (Ctx F) (liftKind t)
  | .bvar i => .bvar (var i)
  | .fvar i => .fvar (var i)
  | .app Item1SchemaChallenge.Func.zero .nil => .app (σ := language) .zero .nil
  | .app Item1SchemaChallenge.Func.succ (.cons a .nil) => .app (σ := language) .succ (.cons (term a) .nil)
  | .app Item1SchemaChallenge.Func.add (.cons a (.cons b .nil)) => .app (σ := language) .add (.cons (term a) (.cons (term b) .nil))
  | .app Item1SchemaChallenge.Func.mul (.cons a (.cons b .nil)) => .app (σ := language) .mul (.cons (term a) (.cons (term b) .nil))
termination_by a => a.size
decreasing_by all_goals simp only [FirstOrder.Term.size, Arguments.size]; omega

private def membership {B F : SortContext sig} :
    Arguments sig B F [.num, .set] → Formula language (Ctx B) (Ctx F)
  | .cons a (.cons s .nil) =>
    .rel .belongs (.cons (.app (σ := language) .numeralName (.cons (term a) .nil))
      (.cons (term s) .nil))

/-- Every native number binder remains a number binder. The definition also
admits class parameters, interpreting numerical membership through numeralName. -/
def translate {B F : SortContext sig} : Formula sig B F → Formula language (Ctx B) (Ctx F)
  | .falsum => .falsum
  | .truth => .truth
  | .equal a b => .equal (term a) (term b)
  | .rel () args => membership args
  | .neg p => .neg (translate p)
  | .conj p q => .conj (translate p) (translate q)
  | .disj p q => .disj (translate p) (translate q)
  | .imp p q => .imp (translate p) (translate q)
  | .iff p q => .iff (translate p) (translate q)
  | .forallE t p => .forallE (liftKind t) (translate p)
  | .existsE t p => .existsE (liftKind t) (translate p)

def reduct (M : Model) : Structure sig where
  Carrier t := M.Carrier (liftKind t)
  nonempty _ := M.nonempty _
  funcInterp
    | .zero, .nil => M.funcInterp .zero .nil
    | .succ, .cons x .nil => M.funcInterp .succ (.cons x .nil)
    | .add, .cons x (.cons y .nil) => M.funcInterp .add (.cons x (.cons y .nil))
    | .mul, .cons x (.cons y .nil) => M.funcInterp .mul (.cons x (.cons y .nil))
  relInterp
    | (), .cons x (.cons X .nil) => M.relInterp .belongs (.cons (M.funcInterp .numeralName (.cons x .nil)) (.cons X .nil))

private def pull {B F : SortContext sig} {M : Model}
    (e : Env M (Ctx B) (Ctx F)) : Env (reduct M) B F :=
  ⟨fun i => e.boundVal (var i), fun i => e.freeVal (var i)⟩

private theorem pull_push {B F : SortContext sig} {M : Model}
    (e : Env M (Ctx B) (Ctx F)) {t : sourceKind} (x : M.Carrier (liftKind t)) :
    pull (B := t::B) (e.pushBound x) = (pull e).pushBound x := by
  apply Env.ext
  · intro _ i; cases i <;> rfl
  · intro _ i; rfl

private theorem term_spec {B F : SortContext sig} {M : Model} (e : Env M (Ctx B) (Ctx F))
    {t : sourceKind} : (a : FirstOrder.Term sig B F t) → (term a).eval e = a.eval (pull e)
  | .bvar _ => by rw [term]; rfl
  | .fvar _ => by rw [term]; rfl
  | .app Item1SchemaChallenge.Func.zero .nil => by rw [term]; rfl
  | .app Item1SchemaChallenge.Func.succ (.cons a .nil) => by
    rw [term]
    change M.funcInterp .succ (.cons ((term a).eval e) .nil) = _
    rw [term_spec e a]; rfl
  | .app Item1SchemaChallenge.Func.add (.cons a (.cons b .nil)) => by
    rw [term]
    change M.funcInterp .add (.cons ((term a).eval e) (.cons ((term b).eval e) .nil)) = _
    rw [term_spec e a, term_spec e b]; rfl
  | .app Item1SchemaChallenge.Func.mul (.cons a (.cons b .nil)) => by
    rw [term]
    change M.funcInterp .mul (.cons ((term a).eval e) (.cons ((term b).eval e) .nil)) = _
    rw [term_spec e a, term_spec e b]; rfl
termination_by a => a.size
decreasing_by all_goals simp only [FirstOrder.Term.size, Arguments.size]; omega

private theorem membership_spec {B F : SortContext sig} {M : Model} (e : Env M (Ctx B) (Ctx F)) :
    (args : Arguments sig B F [.num,.set]) →
    (membership args).satisfies e ↔ (Formula.rel () args).satisfies (pull e)
  | .cons a (.cons s .nil) => by
    change M.relInterp .belongs (.cons (M.funcInterp .numeralName (.cons ((term a).eval e) .nil))
      (.cons ((term s).eval e) .nil)) ↔ _
    rw [term_spec e a, term_spec e s]; rfl

theorem translate_spec {B F : SortContext sig} {M : Model} (a : Formula sig B F)
    (e : Env M (Ctx B) (Ctx F)) :
    (translate a).satisfies e ↔ a.satisfies (pull e) := by
  induction a with
  | falsum | truth => rfl
  | equal a b =>
    change (term a).eval e = (term b).eval e ↔ _
    rw [term_spec, term_spec]; rfl
  | rel r args => cases r; exact membership_spec e args
  | neg p ih => exact not_congr (ih e)
  | conj p q hp hq => exact and_congr (hp e) (hq e)
  | disj p q hp hq => exact or_congr (hp e) (hq e)
  | imp p q hp hq => exact imp_congr (hp e) (hq e)
  | iff p q hp hq => exact iff_congr (hp e) (hq e)
  | forallE t p ih =>
    apply forall_congr'; intro x
    simpa only [pull_push] using ih (e.pushBound x)
  | existsE t p ih =>
    apply exists_congr; intro x
    simpa only [pull_push] using ih (e.pushBound x)

/-- A standard-number expansion for checking the numerical translation. Its
graph and cutoff relations do no work in evaluating formulas from arithmetic. -/
def standardModel : Model where
  Carrier | .num | .raw => Nat | .cls => Set Nat
  nonempty | .num | .raw => ⟨0⟩ | .cls => ⟨∅⟩
  funcInterp
    | .zero, .nil => 0
    | .succ, .cons x .nil => x + 1
    | .add, .cons x (.cons y .nil) => x + y
    | .mul, .cons x (.cons y .nil) => x * y
    | .numeralName, .cons x .nil => x
    | .graph, .nil => ∅
    | .cutoff i, .nil => i
  relInterp
    | .belongs, .cons x (.cons X .nil) => x ∈ X
    | .equivName, .cons x (.cons y .nil) => x = y
    | .member, _ | .below, _ | .graphAt, _ => False

/-- The numerical and class reduct is standard when these two bijections
preserve its arithmetic operations and its membership relation. -/
structure StandardReading (I : Structure sig) where
  sort : ∀ t : sourceKind, I.Carrier t ≃ fullModel.Carrier t
  zero : sort .num (I.funcInterp .zero .nil) = (0 : Nat)
  succ : ∀ x, sort .num (I.funcInterp .succ (.cons x .nil)) = (sort .num x : Nat) + 1
  add : ∀ x y, sort .num (I.funcInterp .add (.cons x (.cons y .nil))) = (sort .num x : Nat) + sort .num y
  mul : ∀ x y, sort .num (I.funcInterp .mul (.cons x (.cons y .nil))) = (sort .num x : Nat) * sort .num y
  member : ∀ x X, I.relInterp () (.cons x (.cons X .nil)) ↔ @Set.Mem Nat (sort .set X) (sort .num x)

section
variable {I : Structure sig} (h : StandardReading I)

private def standardEnv {B F : SortContext sig} (e : Env I B F) : Env fullModel B F :=
  ⟨fun {s} i => (h.sort s).toFun (e.boundVal i), fun {s} i => (h.sort s).toFun (e.freeVal i)⟩

private theorem standardTerm {B F : SortContext sig} (e : Env I B F)
    {t : sourceKind} : (a : FirstOrder.Term sig B F t) → h.sort t (a.eval e) = a.eval (standardEnv h e)
  | .bvar _ | .fvar _ => rfl
  | .app Item1SchemaChallenge.Func.zero .nil => h.zero
  | .app Item1SchemaChallenge.Func.succ (.cons a .nil) => (h.succ _).trans (congrArg (· + 1) (standardTerm e a))
  | .app Item1SchemaChallenge.Func.add (.cons a (.cons b .nil)) => (h.add _ _).trans (congrArg₂ Nat.add (standardTerm e a) (standardTerm e b))
  | .app Item1SchemaChallenge.Func.mul (.cons a (.cons b .nil)) => (h.mul _ _).trans (congrArg₂ Nat.mul (standardTerm e a) (standardTerm e b))
termination_by a => a.size
decreasing_by all_goals simp only [FirstOrder.Term.size, Arguments.size]; omega

private theorem standard_push {B F : SortContext sig} (e : Env I B F)
    {t : sourceKind} (x : I.Carrier t) :
    standardEnv h (e.pushBound x) = (standardEnv h e).pushBound (h.sort t x) := by
  apply Env.ext
  · intro _ i; cases i <;> rfl
  · intro _ i; rfl

private theorem standard_membership {B F : SortContext sig} (e : Env I B F) :
    (args : Arguments sig B F [.num,.set]) →
      (Formula.rel () args).satisfies e ↔ (Formula.rel () args).satisfies (standardEnv h e)
  | .cons a (.cons X .nil) => by
    apply (h.member (a.eval e) (X.eval e)).trans
    change (@Set.Mem Nat (h.sort .set (X.eval e)) (h.sort .num (a.eval e))) ↔
      @Set.Mem Nat (X.eval (standardEnv h e)) (a.eval (standardEnv h e))
    rw [standardTerm h, standardTerm h]

private theorem standard_satisfies {B F : SortContext sig} (a : Formula sig B F)
    (e : Env I B F) : a.satisfies e ↔ a.satisfies (standardEnv h e) := by
  induction a with
  | falsum | truth => rfl
  | equal a b =>
    change a.eval e = b.eval e ↔ a.eval (standardEnv h e) = b.eval (standardEnv h e)
    rw [← standardTerm h e a, ← standardTerm h e b]
    exact (h.sort _).injective.eq_iff.symm
  | rel r args => cases r; exact standard_membership h e args
  | neg p ih => exact not_congr (ih e)
  | conj p q hp hq => exact and_congr (hp e) (hq e)
  | disj p q hp hq => exact or_congr (hp e) (hq e)
  | imp p q hp hq => exact imp_congr (hp e) (hq e)
  | iff p q hp hq => exact iff_congr (hp e) (hq e)
  | forallE t p ih =>
    change (∀ x, p.satisfies (e.pushBound x)) ↔ ∀ y, p.satisfies ((standardEnv h e).pushBound y)
    refine (Equiv.forall_congr (h.sort t) ?_)
    intro x; simpa only [standard_push] using ih (e.pushBound x)
  | existsE t p ih =>
    change (∃ x, p.satisfies (e.pushBound x)) ↔ ∃ y, p.satisfies ((standardEnv h e).pushBound y)
    refine (Equiv.exists_congr (h.sort t) ?_)
    intro x; simpa only [standard_push] using ih (e.pushBound x)

end

private def standard : StandardReading (reduct standardModel) where
  sort s := by cases s <;> exact Equiv.refl _
  zero := rfl
  succ _ := rfl
  add _ _ := rfl
  mul _ _ := rfl
  member _ _ := Iff.rfl

end LaverWA0.NumericalEndpoint
