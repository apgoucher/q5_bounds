import Q5Bounds.Q5.Lower.RejectPatterns
import Q5Bounds.Q5.Lower.UniformInput

/-!
# Checking the outer translation in a request header

A single pattern checks the matrix payload and the proof header together.
The sort indices, the empty proof context and the translated domain tests
are fixed. The four holes admit the two matrix children and their two
translations. Deeper comparisons must be made separately.
-/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectRoot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)
open Item1IntrinsicQuantified (N)
open CodePair (join join_eq)
open Coding (pair)
open RejectPath (Pattern)
open RejectPath.Pattern (node x y z w)

variable {T : Theory lang} {B F : SortContext lang}

/- Emit the fixed syntax as nested pairs rather than as a unary numeral
for a whole formula code. Only tags and variable indices need literals. -/
mutual
  private def fixedTerm : {s : lang.SortSymbol} → Term lang B F s → Pattern
    | _, .bvar v => node (.lit 0) (.lit v.index)
    | _, .fvar v => node (.lit 1) (.lit v.index)
    | _, .app _ ts => node (.lit 2) (fixedArgs ts)

  private def fixedArgs : {S : SortContext lang} → Arguments lang B F S → Pattern
    | _, .nil => .lit 0
    | _, .cons t ts => node (fixedTerm t) (fixedArgs ts)
end

private def fixed : {B F : SortContext lang} → Formula lang B F → Pattern
  | _, _, .falsum => node (.lit 0) (.lit 0)
  | _, _, .truth => node (.lit 1) (.lit 0)
  | _, _, .rel _ ts => node (.lit 2) (fixedArgs ts)
  | _, _, .equal t u => node (.lit 3) (node (fixedTerm t) (fixedTerm u))
  | _, _, .neg p => node (.lit 4) (fixed p)
  | _, _, .conj p q => node (.lit 5) (node (fixed p) (fixed q))
  | _, _, .disj p q => node (.lit 6) (node (fixed p) (fixed q))
  | _, _, .imp p q => node (.lit 7) (node (fixed p) (fixed q))
  | _, _, .iff p q => node (.lit 8) (node (fixed p) (fixed q))
  | _, _, .forallE _ p => node (.lit 9) (fixed p)
  | _, _, .existsE _ p => node (.lit 10) (fixed p)

mutual
  private theorem read_term (a b c d : Nat) {s : lang.SortSymbol} (t : Term lang B F s) :
      (fixedTerm t).read a b c d = LineCode.term t := by
    cases t with
    | bvar | fvar => rfl
    | app _ ts =>
      rw [fixedTerm,Pattern.read,read_args]
      rfl

  private theorem read_args (a b c d : Nat) {S : SortContext lang} (ts : Arguments lang B F S) :
      (fixedArgs ts).read a b c d = LineCode.args ts := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      rw [fixedArgs,Pattern.read,read_term,read_args]
      rfl
end

private theorem read_fixed (a b c d : Nat) (p : Formula lang B F) :
    (fixed p).read a b c d = LineCode.formula p := by
  induction p <;> simp only [fixed,Pattern.read,read_args,read_term, *] <;> rfl

open private LaverWA0.WholenessProof.onTuple LaverWA0.WholenessProof.top
  LaverWA0.WholenessProof.wk from Q5Bounds.Theory.WholenessProof
open private LaverWA0.SetArithmetic.noSlots LaverWA0.SetArithmetic.Slots.up
  from Q5Bounds.Theory.Arithmetic

private def first : Fin 1 → Term lang [()] [] () :=
  Fin.cases LaverWA0.WholenessProof.top (LaverWA0.WholenessProof.wk ∘ Fin.elim0)
private def second : Fin 2 → Term lang [(),()] [] () :=
  Fin.cases LaverWA0.WholenessProof.top (LaverWA0.WholenessProof.wk ∘ first)

private def domain {k} (S : SetArithmetic.Symbols) {n : Nat}
    (ρ : Fin (n+1) → Term lang k [] ()) :=
  fixed (LaverWA0.WholenessProof.onTuple (SetArithmetic.rename (fun _ => 0) S.domain) ρ)

private def bot : Pattern := node (.lit 0) (.lit 0)
private def imp (a b : Pattern) := node (.lit 7) (node a b)
private def neg (a : Pattern) := imp a bot
private def conj (a b : Pattern) := neg (imp a (neg b))
private def all (a : Pattern) := node (.lit 9) a
private def ex (a : Pattern) := neg (all (neg a))

/-- MatrixCode places a tag before this payload. Equality and the
two quantifiers must record the numerical sort. -/
private def payload : Nat → Pattern
  | 0 | 1 => .lit 0
  | 3 => node (.lit 0) (node x y)
  | 4 => x
  | 9 | 10 => node (.lit 0) x
  | _ => node x y

private def translated (S : SetArithmetic.Symbols) : Nat → Pattern
  | 0 => bot
  | 1 => imp bot bot
  | 3 => ex (conj z w)
  | 4 => neg z
  | 5 => conj z w
  | 6 => imp (neg z) w
  | 7 => imp z w
  | 8 => conj (imp z w) (imp w z)
  | 9 => all (imp (domain S second) z)
  | 10 => ex (conj (domain S second) z)
  | _ => bot

def root (S : SetArithmetic.Symbols) (i : Nat) : Pattern :=
  node (payload i) (node (.lit 0) (ex (conj (domain S first) (translated S i))))

def part (S : SetArithmetic.Symbols) (p : Matrix) :=
  LineCode.formula (LaverWA0.WholenessProof.onTuple
    (SetArithmetic.formula S LaverWA0.SetArithmetic.noSlots.bind p) first)

private def quantified (S : SetArithmetic.Symbols)
    (p : Formula Item1SchemaChallenge.sig [N,N] []) :=
  LineCode.formula (LaverWA0.WholenessProof.onTuple
    (SetArithmetic.formula S LaverWA0.SetArithmetic.noSlots.bind.bind p) second)

private def value (S : SetArithmetic.Symbols) (t : Term Item1SchemaChallenge.sig [N] [] N) :=
  LineCode.formula (LaverWA0.WholenessProof.onTuple
    (SetArithmetic.graph S (LaverWA0.SetArithmetic.Slots.up LaverWA0.SetArithmetic.noSlots.bind) 0 t)
    second)

private def header (S : SetArithmetic.Symbols) (p : Matrix) :=
  join 0 (LineCode.formula (WholenessProof.pureSentence
    (SetArithmetic.sentence S (.existsE N p))))

def Compatible (S : SetArithmetic.Symbols) (i m h : Nat) : Prop :=
  i ≠ 2 ∧ i < 11 ∧ (root S i).Matches (join m h)

/-- The numerical test fixes the entire guard on the outer existential.
For a quantified matrix it also fixes the guard on the inner variable. -/
private theorem shape (S : SetArithmetic.Symbols) (p : Matrix)
    (hp : Item1IntrinsicArithmeticLeaves.Arithmetic p) :
    ∃ i m, MatrixCode.encode p = join i m ∧ Compatible S i m (header S p) := by
  cases p
  case' falsum => refine ⟨0,0,rfl,by decide,by decide,0,0,0,0,?_⟩
  case' truth => refine ⟨1,0,rfl,by decide,by decide,0,0,0,0,?_⟩
  case' rel => exact hp.elim
  case' equal i a b =>
    change i = N at hp
    subst i
    refine ⟨3,join 0 (join (MatrixCode.term a) (MatrixCode.term b)),rfl,by decide,by decide,
      MatrixCode.term a,MatrixCode.term b,value S a,value S b,?_⟩
  case' neg a => refine ⟨4,MatrixCode.form a,rfl,by decide,by decide,MatrixCode.form a,0,part S a,0,?_⟩
  case' conj a b => refine ⟨5,join (MatrixCode.form a) (MatrixCode.form b),rfl,by decide,by decide,
      MatrixCode.form a,MatrixCode.form b,part S a,part S b,?_⟩
  case' disj a b => refine ⟨6,join (MatrixCode.form a) (MatrixCode.form b),rfl,by decide,by decide,
      MatrixCode.form a,MatrixCode.form b,part S a,part S b,?_⟩
  case' imp a b => refine ⟨7,join (MatrixCode.form a) (MatrixCode.form b),rfl,by decide,by decide,
      MatrixCode.form a,MatrixCode.form b,part S a,part S b,?_⟩
  case' iff a b => refine ⟨8,join (MatrixCode.form a) (MatrixCode.form b),rfl,by decide,by decide,
      MatrixCode.form a,MatrixCode.form b,part S a,part S b,?_⟩
  case' forallE i a =>
    obtain ⟨rfl,_⟩ := hp
    refine ⟨9,join 0 (MatrixCode.form a),rfl,by decide,by decide,MatrixCode.form a,0,quantified S a,0,?_⟩
  case' existsE i a =>
    obtain ⟨rfl,_⟩ := hp
    refine ⟨10,join 0 (MatrixCode.form a),rfl,by decide,by decide,MatrixCode.form a,0,quantified S a,0,?_⟩
  all_goals
    simp only [root,payload,translated,ex,conj,neg,imp,all,bot,domain,Pattern.read,read_fixed]
    rfl

/-- The expected outer conclusion code as a function of the translated
matrix body. The whole domain test is part of the check. -/
def outerCode (S : SetArithmetic.Symbols) (body : Nat) :=
  (ex (conj (domain S first) x)).read body 0 0 0

theorem translated_header (S : SetArithmetic.Symbols) (p : Matrix) :
    LineCode.formula (WholenessProof.pureSentence (SetArithmetic.sentence S (.existsE N p))) =
      outerCode S (part S p) := by
  simp only [outerCode,ex,conj,neg,imp,all,bot,domain,Pattern.read,read_fixed]
  rfl

/-- The input has the form ((tag,payload),(header,tail)). Register 10
holds (payload,header), so a negative pattern test is used only after
the search has actually reached the whole value it needs to inspect. -/
def badRoot : P :=
  .ex 7 (.ex 8 (.ex 9 (.ex 6 (.ex 10 <|
    .both (.eq (.var 1) (pair (pair (E.var 7) (.var 8)) (pair (E.var 9) (.var 6)))) <|
    .both (.eq (.var 10) (pair (E.var 8) (.var 9))) <|
    .neg (.both (.neg (.eq (.var 7) (.lit 2)))
      (Pattern.select (root ArithmeticPath.canonical) 11))))))

private def store (ρ : Nat → Nat) (i m h t u : Nat) :=
  extend (extend (extend (extend (extend ρ 7 i) 8 m) 9 h) 6 t) 10 u

def Mismatch (input : Nat) : Prop :=
  ∃ i m h t, input = join (join i m) (join h t) ∧
    ¬ Compatible ArithmeticPath.canonical i m h

theorem fields (L : Nat) (ρ : Nat → Nat) :
    badRoot.limited L ρ ↔
    ∃ i, i < L ∧ ∃ m, m < L ∧ ∃ h, h < L ∧ ∃ t, t < L ∧
      ρ 1 = join (join i m) (join h t) ∧ join m h < L ∧
      ¬ Compatible ArithmeticPath.canonical i m h := by
  let scan := Pattern.select (root ArithmeticPath.canonical) 11
  change (∃ i, i < L ∧ ∃ m, m < L ∧ ∃ h, h < L ∧ ∃ t, t < L ∧ ∃ u, u < L ∧
    ρ 1 = join (join i m) (join h t) ∧ u = join m h ∧
    ¬ (i ≠ 2 ∧ scan.limited L (store ρ i m h t u))) ↔ _
  have hit (i m h t : Nat) (bound : join m h < L) :
      (i ≠ 2 ∧ scan.limited L (store ρ i m h t (join m h))) ↔
        Compatible ArithmeticPath.canonical i m h :=
    and_congr Iff.rfl (Pattern.select_iff _ _ _ _ bound)
  constructor
  · rintro ⟨i,hi,m,hm,h,hh,t,ht,_,hu,eq,rfl,no⟩
    exact ⟨i,hi,m,hm,h,hh,t,ht,eq,hu,fun ok => no ((hit i m h t hu).mpr ok)⟩
  · rintro ⟨i,hi,m,hm,h,hh,t,ht,eq,hu,no⟩
    exact ⟨i,hi,m,hm,h,hh,t,ht,_,hu,eq,rfl,fun ok => no ((hit i m h t hu).mp ok)⟩

theorem sound {L : Nat} {ρ : Nat → Nat} (hit : badRoot.limited L ρ) : Mismatch (ρ 1) := by
  obtain ⟨i,_,m,_,h,_,t,_,eq,_,bad⟩ := (fields L ρ).mp hit
  exact ⟨i,m,h,t,eq,bad⟩

theorem safe : Rejector T badRoot := by
  intro p hp D n L hit
  obtain ⟨i,m,h,t,eq,bad⟩ := sound hit
  change ProofCode.input D = _ at eq
  obtain ⟨k,v,code,good⟩ := shape ArithmeticPath.canonical p hp.arithmetic
  have dec : ∃ u, ProofCode.tree D = join (header ArithmeticPath.canonical p) u := by
    rw [ProofCode.tree.eq_def]
    exact ⟨_,rfl⟩
  obtain ⟨u,tail⟩ := dec
  rw [ProofCode.input,code,tail,join_eq,join_eq,join_eq] at eq
  obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := eq
  exact bad good

end Q5Bounds.Q5.Lower.MatrixEval.RejectRoot
