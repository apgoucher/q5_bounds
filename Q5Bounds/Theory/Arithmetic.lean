import Q5Bounds.Theory.SetTheory
import Q5Bounds.Foundation.Logic.Semantics

/-!
Numerical syntax and its interpretation in models of set theory.
The signature and the syntactic arithmetic fragment come from
`z2_eq_bm4` (StructuralExample, SchemaChallenge, IntrinsicQuantified,
ComparisonEvidence and IntrinsicArithmeticLeaves). The translation
comes from `laver_wa0/SetArithmetic.lean`.
-/

namespace Item1StructuralExample

inductive SortName | num | set deriving DecidableEq

end Item1StructuralExample

namespace Item1SchemaChallenge

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

open Item1StructuralExample (SortName)

inductive Func | zero | succ | add | mul

abbrev sig : Signature where
  SortSymbol := SortName
  FuncSymbol := Func
  RelSymbol := Unit
  funcDomain | .zero => [] | .succ => [.num] | .add | .mul => [.num,.num]
  funcCodomain _ := .num
  relDomain _ := [.num,.set]

/-- Numerical induction uses ordinary naturals. Set parameters can range over
any inhabited name type, with membership implemented by tokens. -/
class NameInterpretation where
  Names : Type
  defaultName : Names
  membership : Nat → Names → Prop

instance (priority := low) standardNames : NameInterpretation where
  Names := Nat → Prop
  defaultName := fun _ => False
  membership := fun n X => X n

private abbrev NameCarrier (a : NameInterpretation) : Item1StructuralExample.SortName → Type
  | .num => Nat
  | .set => a.Names

abbrev nameStructure (a : NameInterpretation) : Structure sig where
  Carrier := NameCarrier a
  nonempty | .num => ⟨0⟩ | .set => ⟨a.defaultName⟩
  funcInterp | .zero, .nil => 0 | .succ, .cons n .nil => n+1
             | .add, .cons n (.cons k .nil) => n+k
             | .mul, .cons n (.cons k .nil) => n*k
  relInterp | (), .cons n (.cons X .nil) => a.membership n X

/-- The standard model on natural numbers and sets of natural numbers. -/
abbrev fullModel : Structure sig := nameStructure standardNames

end Item1SchemaChallenge

namespace Item1IntrinsicQuantified
abbrev N := Item1StructuralExample.SortName.num
end Item1IntrinsicQuantified

namespace Item1ComparisonEvidence

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

variable {σ : Signature.{0,0,0}}

/-- Only tagged numerical sorts can be quantified. Other symbols in the
ambient language may still represent an impredicative set or the oracle. -/
def Supported (numerical : σ.SortSymbol → Prop) (ordinary : σ.RelSymbol → Prop)
    {B F} : Formula σ B F → Prop
  | .truth | .falsum => True
  | .rel r _ => ordinary r
  | .equal (sort := s) _ _ => numerical s
  | .neg a => Supported numerical ordinary a
  | .imp a b | .iff a b | .conj a b | .disj a b =>
    Supported numerical ordinary a ∧ Supported numerical ordinary b
  | .forallE s a | .existsE s a => numerical s ∧ Supported numerical ordinary a

end Item1ComparisonEvidence

namespace Item1IntrinsicArithmeticLeaves
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)

abbrev Arithmetic {B F} (a : Formula sig B F) :=
  Item1ComparisonEvidence.Supported (· = N) (fun _ => False) a

end Item1IntrinsicArithmeticLeaves

/-! Relational interpretation of the native numerical language in pure set
formulas. The presented number sort may be nonstandard. All five defining
formulas may quantify over arbitrary sets. -/
namespace LaverWA0.SetArithmetic
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open CutoffReflection (Eval)

abbrev Form := HF.Formula
abbrev Holds {A : Type*} (mem : A → A → Prop) {n} (φ : Form n) (ρ : Fin n → A) :=
  Eval Eq mem (fun _ => True) φ ρ

def rename {n m} (f : Fin n → Fin m) : Form n → Form m
  | .bot => .bot
  | .eq i j => .eq (f i) (f j)
  | .mem i j => .mem (f i) (f j)
  | .imp a b => .imp (rename f a) (rename f b)
  | .all a => .all (rename (Fin.cases 0 (Fin.succ ∘ f)) a)

/-- Renaming commutes with evaluation both in the ambient model and
inside a specified rank. -/
theorem eval_rename {A : Type*} {mem : A → A → Prop} {D : A → Prop}
    {n m} (f : Fin n → Fin m) (p : Form n) (ρ : Fin m → A) :
    Eval Eq mem D (rename f p) ρ ↔ Eval Eq mem D p (ρ ∘ f) := by
  induction p generalizing m with
  | bot | eq | mem => rfl
  | imp a b ha hb => exact imp_congr (ha f ρ) (hb f ρ)
  | all a ih =>
    apply forall_congr'; intro x
    apply imp_congr_right; intro _
    apply (ih _ _).trans
    have e : Fin.cases x ρ ∘ Fin.cases 0 (Fin.succ ∘ f) = Fin.cases x (ρ ∘ f) := by
      funext i; exact Fin.cases rfl (fun _ => rfl) i
    rw [e]

theorem holds_rename {A : Type*} {mem : A → A → Prop} {n m} (f : Fin n → Fin m)
    (p : Form n) (ρ : Fin m → A) : Holds mem (rename f p) ρ ↔ Holds mem p (ρ ∘ f) :=
  eval_rename f p ρ

structure Symbols where
  domain : Form 1
  zero : Form 1
  succ : Form 2
  add : Form 3
  mul : Form 3

def two {X : Type*} (a b : X) : Fin 2 → X := Fin.cases a (fun _ => b)
def three {X : Type*} (a b c : X) : Fin 3 → X := Fin.cases a (two b c)

theorem two_map {A B : Type*} (f : A → B) (x y : A) : f ∘ two x y = two (f x) (f y) := by
  funext i; exact Fin.cases rfl (fun _ => rfl) i
theorem three_map {A B : Type*} (f : A → B) (x y z : A) :
    f ∘ three x y z = three (f x) (f y) (f z) := by
  funext i; exact Fin.cases rfl (fun j => congrFun (two_map f y z) j) i

private def neg {n} (a : Form n) : Form n := .imp a .bot
private def conj {n} (a b : Form n) : Form n := neg (.imp a (neg b))
private def ex {n} (a : Form (n+1)) : Form n := neg (.all (neg a))

structure Slots (B F : SortContext sig) (n : Nat) where
  bound : Variable B N → Fin n
  free : Variable F N → Fin n

private def Slots.up {B F n} (s : Slots B F n) : Slots B F (n+1) :=
  ⟨Fin.succ ∘ s.bound, Fin.succ ∘ s.free⟩

def Slots.bind {B F n} (s : Slots B F n) : Slots (N::B) F (n+1) where
  bound | .here => 0 | .there i => (s.bound i).succ
  free i := (s.free i).succ

private abbrev Num (B F : SortContext sig) := FirstOrder.Term sig B F N

/-- The last argument is the object which the term denotes. Auxiliary values
of the subterms are bound by ordinary existential set quantifiers. -/
def graph (S : Symbols) {B F n} (s : Slots B F n) (z : Fin n) : Num B F → Form n
  | .bvar i => .eq z (s.bound i)
  | .fvar i => .eq z (s.free i)
  | .app Item1SchemaChallenge.Func.zero .nil => rename (fun _ => z) S.zero
  | .app Item1SchemaChallenge.Func.succ (.cons a .nil) =>
    ex (conj (graph S s.up 0 a) (rename (two 0 z.succ) S.succ))
  | .app Item1SchemaChallenge.Func.add (.cons a (.cons b .nil)) =>
    ex (ex (conj (graph S s.up.up 1 a) (conj (graph S s.up.up 0 b) (rename (three 1 0 z.succ.succ) S.add))))
  | .app Item1SchemaChallenge.Func.mul (.cons a (.cons b .nil)) =>
    ex (ex (conj (graph S s.up.up 1 a) (conj (graph S s.up.up 0 b) (rename (three 1 0 z.succ.succ) S.mul))))
termination_by t => t.size
decreasing_by all_goals simp only [FirstOrder.Term.size, Arguments.size]; omega

/-- Quantifiers range over the presented number domain. The arithmetic
fragment excludes class quantifiers, class equality and membership. -/
def formula (S : Symbols) {B F n} (s : Slots B F n) : Formula sig B F → Form n
  | .falsum => .bot
  | .truth => .imp .bot .bot
  | .rel _ _ | .equal (sort := .set) _ _ => .bot
  | .equal (sort := .num) a b => ex (conj (graph S s.up 0 a) (graph S s.up 0 b))
  | .neg a => neg (formula S s a)
  | .imp a b => .imp (formula S s a) (formula S s b)
  | .disj a b => .imp (neg (formula S s a)) (formula S s b)
  | .conj a b => conj (formula S s a) (formula S s b)
  | .iff a b => conj (.imp (formula S s a) (formula S s b)) (.imp (formula S s b) (formula S s a))
  | .forallE .num a => .all (.imp (rename (fun _ => 0) S.domain) (formula S s.bind a))
  | .existsE .num a => ex (conj (rename (fun _ => 0) S.domain) (formula S s.bind a))
  | .forallE .set _ | .existsE .set _ => .bot

private def noSlots : Slots [] [] 0 := ⟨(fun i => nomatch i), (fun i => nomatch i)⟩

def sentence (S : Symbols) (p : Sentence sig) : Form 0 := formula S noSlots p

end LaverWA0.SetArithmetic
