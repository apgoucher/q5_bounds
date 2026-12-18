import Q5Bounds.Q5.Lower.MatrixCode
import Q5Bounds.Q5.Lower.MatrixEvalSyntax

/-! Local correctness of a partial evaluation table. Entries for
quantifiers only have to cover their bounded range. A term bound under
one or two weakenings is evaluated with dummy values in the extra slots. -/

namespace Q5Bounds.Q5.Lower.MatrixEval
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig fullModel)
open Item1IntrinsicQuantified (N)
open CodePair (join)
open MatrixCode (term form)

class Coding (α : Type) where
  num : Nat → α
  pair : α → α → α

instance : Coding Nat := ⟨id,join⟩
instance : Coding E := ⟨.lit,.bin .pair⟩
open Coding

section
variable {α : Type} [Coding α]
def bvar (i : α) := pair (num 0) i
def app (f : Nat) (args : α) := pair (num 2) (pair (num f) args)
def zero (α : Type) [Coding α] : α := app 0 (num 0)
def succ (x : α) := app 1 (pair x (num 0))
def binary (f : Nat) (x y : α) := app f (pair x (pair y (num 0)))
def op (f : Nat) (x y : α) := pair (num f) (pair x y)
def equal (x y : α) := pair (num 3) (pair (num 0) (pair x y))
def quant (tag : Nat) (p : α) := pair (num tag) (pair (num 0) p)
def ltCode (x y : α) := quant 10 (equal (binary 2 x (succ (bvar (num 0)))) y)
def exCode (t p : α) := quant 10 (op 5 (ltCode (bvar (num 1)) t) p)
def allCode (t p : α) := quant 9 (op 7 (ltCode (bvar (num 1)) t) p)
end

abbrev Rows := Nat → Nat → Nat → Prop

/-- The first argument of a row is the syntax, the second the stack
of bound variables and the third the value. Formula values mean true
exactly when they are 1. -/
structure Valid (T A : Rows) : Prop where
  here : ∀ x a b : Nat, T (bvar 0) (pair x a) b → b = x
  there : ∀ i x a b : Nat, T (bvar (i+1)) (pair x a) b → T (bvar i) a b
  zero : ∀ a b, T (zero Nat) a b → b = 0
  succ : ∀ x a b, T (succ x) a b → ∃ u, T x a u ∧ b = u+1
  add : ∀ x y a b, T (binary 2 x y) a b → ∃ u v, T x a u ∧ T y a v ∧ b = u+v
  mul : ∀ x y a b, T (binary 3 x y) a b → ∃ u v, T x a u ∧ T y a v ∧ b = u*v
  top : ∀ a b, A (pair 1 0) a b → b = 1
  bot : ∀ a b, A (pair 0 0) a b → ¬ b = 1
  eq : ∀ x y a b, A (equal x y) a b →
    ∃ u v, T x a u ∧ T y a v ∧ (b = 1 ↔ u = v)
  lt : ∀ x y a b, A (ltCode x y) a b →
    ∃ u v, T x (pair 0 a) u ∧ T y (pair 0 a) v ∧ (b = 1 ↔ u < v)
  neg : ∀ x a b, A (pair 4 x) a b → ∃ u, A x a u ∧ (b = 1 ↔ ¬u = 1)
  and : ∀ x y a b, A (op 5 x y) a b →
    ∃ u v, A x a u ∧ A y a v ∧ (b = 1 ↔ u = 1 ∧ v = 1)
  or : ∀ x y a b, A (op 6 x y) a b →
    ∃ u v, A x a u ∧ A y a v ∧ (b = 1 ↔ u = 1 ∨ v = 1)
  imp : ∀ x y a b, A (op 7 x y) a b →
    ∃ u v, A x a u ∧ A y a v ∧ (b = 1 ↔ (u = 1 → v = 1))
  iff : ∀ x y a b, A (op 8 x y) a b →
    ∃ u v, A x a u ∧ A y a v ∧ (b = 1 ↔ (u = 1 ↔ v = 1))
  ex : ∀ t p a b, A (exCode t p) a b →
    ∃ w, T t (pair 0 (pair 0 a)) w ∧
      ((b = 1 → ∃ i, i < w ∧ A p (pair i a) 1) ∧
       (¬ b = 1 → ∀ i, i < w → A p (pair i a) 0))
  all : ∀ t p a b, A (allCode t p) a b →
    ∃ w, T t (pair 0 (pair 0 a)) w ∧
      ((b = 1 → ∀ i, i < w → A p (pair i a) 1) ∧
       (¬ b = 1 → ∃ i, i < w ∧ A p (pair i a) 0))

abbrev Assignment (B : SortContext sig) := Env fullModel B []
variable {B : SortContext sig} {T A : Rows} {a b : Nat} {η : Assignment B}

def Fits (T : Rows) (η : Assignment B) (a : Nat) :=
  ∀ (i : Variable B N) n, T (bvar i.index) a n → n = η.boundVal i

def bind (η : Assignment B) (x : Nat) : Assignment (N::B) :=
  @Env.pushBound sig fullModel B [] N η x

theorem Fits.bind (h : Fits T η a) (ok : Valid T A) (x : Nat) :
    Fits T (MatrixEval.bind η x) (pair x a) := by
  intro i n hit
  cases i with
  | here => exact ok.here _ _ _ hit
  | there i => exact h i n (ok.there i.index x a n hit)

abbrev Arg (B : SortContext sig) := Term sig B [] N

theorem term_value (ok : Valid T A) (env : Fits T η a) :
    (t : Arg B) → ∀ n, T (term t) a n → n = t.eval η
  | .bvar i, n, hit => env i n hit
  | .fvar i, _, _ => nomatch i
  | .app Item1SchemaChallenge.Func.zero .nil, n, hit => ok.zero a n hit
  | .app Item1SchemaChallenge.Func.succ (.cons x .nil), n, hit => by
    obtain ⟨u,h,e⟩ := ok.succ (term x) a n hit
    exact e.trans (congrArg Nat.succ (term_value ok env x u h))
  | .app Item1SchemaChallenge.Func.add (.cons x (.cons y .nil)), n, hit => by
    obtain ⟨u,v,h,k,e⟩ := ok.add (term x) (term y) a n hit
    exact e.trans (congrArg₂ Nat.add (term_value ok env x u h) (term_value ok env y v k))
  | .app Item1SchemaChallenge.Func.mul (.cons x (.cons y .nil)), n, hit => by
    obtain ⟨u,v,h,k,e⟩ := ok.mul (term x) (term y) a n hit
    exact e.trans (congrArg₂ Nat.mul (term_value ok env x u h) (term_value ok env y v k))
termination_by t _ _ => t.size
decreasing_by all_goals simp only [FirstOrder.Term.size,Arguments.size]; omega

def readArg (t : Arg B) (η : Assignment B) : Nat := t.eval η
abbrev shift (t : Arg B) : Arg (N::B) := t.weakenBound N

theorem shift_value (t : Arg B) (η : Assignment B) (x : Nat) :
    readArg (shift t) (bind η x) = readArg t η :=
  Term.eval_weakenBound ..

theorem less_iff (x y : Arg B) (η : Assignment B) :
    (RawEndpoint.lt x y).satisfies η ↔ readArg x η < readArg y η := by
  change (∃ n : Nat, readArg (shift x) (bind η n) + (n+1) = readArg (shift y) (bind η n)) ↔ _
  simp only [shift_value]
  constructor
  · rintro ⟨n,h⟩; omega
  · intro h; exact ⟨readArg y η - readArg x η - 1,by omega⟩

theorem limit_iff (t : Arg B) (η : Assignment B) (i : Nat) :
    (RawEndpoint.lt (.bvar .here) (shift t)).satisfies (bind η i) ↔ i < readArg t η := by
  rw [less_iff,shift_value]
  rfl

theorem twice (ok : Valid T A) (env : Fits T η a) (t : Arg B) (w : Nat)
    (h : T (term (shift (shift t))) (pair 0 (pair 0 a)) w) :
    w = readArg t η := by
  have eq : w = readArg (shift (shift t)) (bind (bind η 0) 0) :=
    term_value ok ((env.bind ok 0).bind ok 0) _ w h
  rwa [shift_value,shift_value] at eq

open private Q5Bounds.Q5.Lower.MatrixCode.func Q5Bounds.Q5.Lower.MatrixCode.kind
  from Q5Bounds.Q5.Lower.MatrixCode

theorem form_lt (x y : Arg B) :
    form (RawEndpoint.lt x y) = ltCode (term (shift x)) (term (shift y)) := by
  simp only [RawEndpoint.lt,form,term,MatrixCode.terms,Q5Bounds.Q5.Lower.MatrixCode.func,Q5Bounds.Q5.Lower.MatrixCode.kind,
    ltCode,quant,equal,binary,app,succ,bvar,shift,N,Variable.index]
  rfl

theorem form_ex (t : Arg B) (p : Formula sig (N::B) []) :
    form (.existsE N ((RawEndpoint.lt (.bvar .here) (shift t)).conj p)) =
      exCode (term (shift (shift t))) (form p) := by
  rw [form,form,form_lt]
  rfl

theorem form_all (t : Arg B) (p : Formula sig (N::B) []) :
    form (.forallE N ((RawEndpoint.lt (.bvar .here) (shift t)).imp p)) =
      allCode (term (shift (shift t))) (form p) := by
  rw [form,form,form_lt]
  rfl

set_option maxHeartbeats 600000 in
theorem row_value (ok : Valid T A) (env : Fits T η a) {p : Formula sig B []}
    (hp : RawEndpoint.Bounded p) (hit : A (form p) a b) :
    b = 1 ↔ p.satisfies η := by
  induction hp generalizing a b with
  | top => exact ⟨fun _ => trivial,fun _ => ok.top a b hit⟩
  | bot => exact ⟨ok.bot a b hit,False.elim⟩
  | eq x y =>
    obtain ⟨u,v,r,s,e⟩ := ok.eq (term x) (term y) a b hit
    exact e.trans (Iff.of_eq (congrArg₂ (Eq (α := Nat)) (term_value ok env x u r) (term_value ok env y v s)))
  | less x y =>
    rw [form_lt] at hit
    obtain ⟨u,v,r,s,e⟩ := ok.lt (term (shift x)) (term (shift y)) a b hit
    have ru : u = readArg (shift x) (bind η 0) := term_value ok (env.bind ok 0) _ u r
    have rv : v = readArg (shift y) (bind η 0) := term_value ok (env.bind ok 0) _ v s
    rw [less_iff,e,ru,rv,shift_value,shift_value]
  | @neg B p _ ih =>
    obtain ⟨u,r,e⟩ := ok.neg (form p) a b hit
    exact e.trans (not_congr (ih env r))
  | @and B p q _ _ ih jh =>
    obtain ⟨u,v,r,s,e⟩ := ok.and (form p) (form q) a b hit
    exact e.trans (and_congr (ih env r) (jh env s))
  | @or B p q _ _ ih jh =>
    obtain ⟨u,v,r,s,e⟩ := ok.or (form p) (form q) a b hit
    exact e.trans (or_congr (ih env r) (jh env s))
  | @imp B p q _ _ ih jh =>
    obtain ⟨u,v,r,s,e⟩ := ok.imp (form p) (form q) a b hit
    exact e.trans (imp_congr (ih env r) (jh env s))
  | @iff B p q _ _ ih jh =>
    obtain ⟨u,v,r,s,e⟩ := ok.iff (form p) (form q) a b hit
    exact e.trans (iff_congr (ih env r) (jh env s))
  | @exLt B p t _ ih =>
    rw [form_ex] at hit
    obtain ⟨w,r,yes,no⟩ := ok.ex (term (shift (shift t))) (form p) a b hit
    rw [twice ok env t w r] at yes no
    constructor
    · intro h
      obtain ⟨i,lt,row⟩ := yes h
      exact ⟨i,(limit_iff t η i).mpr lt,(ih (env.bind ok i) row).mp rfl⟩
    · rintro ⟨i,lt,v⟩
      by_contra bad
      exact Nat.zero_ne_one ((ih (env.bind ok i) (no bad i ((limit_iff t η i).mp lt))).mpr v)
  | @allLt B p t _ ih =>
    rw [form_all] at hit
    obtain ⟨w,r,yes,no⟩ := ok.all (term (shift (shift t))) (form p) a b hit
    rw [twice ok env t w r] at yes no
    constructor
    · intro h i lt
      exact (ih (env.bind ok i) (yes h i ((limit_iff t η i).mp lt))).mp rfl
    · intro h
      by_contra bad
      obtain ⟨i,lt,row⟩ := no bad
      exact Nat.zero_ne_one ((ih (env.bind ok i) row).mpr (h i ((limit_iff t η i).mpr lt)))

theorem accepts {p : Matrix} (ok : Valid T A) (hp : RawEndpoint.Bounded p) (n : Nat)
    (h : A (MatrixCode.encode p) (pair n 0) 1) : witnessed p n := by
  have base : Fits T (Env.empty (M := fullModel)) 0 := fun i => nomatch i
  exact (row_value ok (base.bind ok n) hp h).mp rfl

end Q5Bounds.Q5.Lower.MatrixEval
