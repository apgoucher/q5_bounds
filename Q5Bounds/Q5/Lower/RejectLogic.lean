import Q5Bounds.Q5.Lower.RejectPatterns

/-!
# Arithmetic checks for the Hilbert logical axioms

The patterns mirror the constructors of `HilbertBaseAxiom`. They test all
positions, including repeated positions, in propositional instances. The
logical variables here stand for codes. Separate syntax checks must ensure
that these codes denote well-scoped expressions. For rules that transform a
formula by substitution or weakening, this module tests the outer pattern
and leaves that transformation to a separate check.
-/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)
open CodePair (join join_eq)
open Coding (pair)
open ProofCode (tree)
open LineCode (formula term)

variable {T : Theory lang} {F : SortContext lang} {a : OpenFormula lang F}

namespace Pattern
private def bin (n : Nat) (p q : Pattern) := node (.lit n) (node p q)
private def bot := node (.lit 0) (.lit 0)
private def top := node (.lit 1) (.lit 0)
private def neg (p : Pattern) := node (.lit 4) p
private def all (p : Pattern) := node (.lit 9) p
private def ex (p : Pattern) := node (.lit 10) p
local infixr:55 " ⇒ₚ " => bin 7

/-- For tags 20, 22, 23, 24 and 25 the instantiated body has its own
slot. Tag 24 still shares the same abstracted body in both quantifiers. -/
def logical : Nat → Pattern
  | 0 => (x ⇒ₚ y ⇒ₚ z) ⇒ₚ (x ⇒ₚ y) ⇒ₚ x ⇒ₚ z
  | 1 => x ⇒ₚ x ⇒ₚ x
  | 2 => x ⇒ₚ y ⇒ₚ x
  | 3 => x ⇒ₚ neg x ⇒ₚ y
  | 4 => (neg x ⇒ₚ x) ⇒ₚ x
  | 5 => neg x ⇒ₚ x ⇒ₚ y
  | 6 => (x ⇒ₚ y) ⇒ₚ (neg x ⇒ₚ y) ⇒ₚ y
  | 7 => top
  | 8 => bot ⇒ₚ x
  | 9 => (x ⇒ₚ bot) ⇒ₚ neg x
  | 10 => x ⇒ₚ neg x ⇒ₚ bot
  | 11 => x ⇒ₚ y ⇒ₚ bin 5 x y
  | 12 => bin 5 x y ⇒ₚ x
  | 13 => bin 5 x y ⇒ₚ y
  | 14 => x ⇒ₚ bin 6 x y
  | 15 => y ⇒ₚ bin 6 x y
  | 16 => (x ⇒ₚ z) ⇒ₚ (y ⇒ₚ z) ⇒ₚ bin 6 x y ⇒ₚ z
  | 17 => (x ⇒ₚ y) ⇒ₚ (y ⇒ₚ x) ⇒ₚ bin 8 x y
  | 18 => bin 8 x y ⇒ₚ x ⇒ₚ y
  | 19 => bin 8 x y ⇒ₚ y ⇒ₚ x
  | 20 => all x ⇒ₚ y
  | 21 => all (x ⇒ₚ y) ⇒ₚ all x ⇒ₚ all y
  | 22 => x ⇒ₚ all y
  | 23 => x ⇒ₚ ex y
  | 24 => all (x ⇒ₚ y) ⇒ₚ ex x ⇒ₚ z
  | 25 => bin 3 x y ⇒ₚ z ⇒ₚ w
  | 26 => bin 3 x x
  | _ => bot

private theorem pair_nat (a b : Nat) : pair a b = join a b := rfl
private theorem num_nat (n : Nat) : Coding.num n = n := rfl

local macro "read_pattern" : tactic =>
  `(tactic| (simp only [ProofCode.tag, logical, read, bin, neg, top, bot, all, ex, formula,
    pair_nat, num_nat] <;> rfl))

theorem logical_matches (ax : HilbertBaseAxiom lang a) :
    (logical (ProofCode.tag ax)).Matches (formula a) := by
  unfold Matches
  cases ax with
  | implication_distribution p q r | disjunction_elimination p q r =>
    refine ⟨formula p,formula q,formula r,0,?_⟩
    read_pattern
  | self_implication p | classical p | falsum_elimination p
  | negation_intro p | negation_elimination p =>
    refine ⟨formula p,0,0,0,?_⟩
    read_pattern
  | weakening p q | contradiction p q | explosion p q | case_analysis p q
  | conjunction_intro p q | conjunction_elim_left p q | conjunction_elim_right p q
  | disjunction_intro_left p q | disjunction_intro_right p q
  | biconditional_intro p q | biconditional_elim_left p q | biconditional_elim_right p q =>
    refine ⟨formula p,formula q,0,0,?_⟩
    read_pattern
  | truth_intro => refine ⟨0,0,0,0,?_⟩; read_pattern
  | forall_specialization _ p t =>
    refine ⟨formula p,formula (p.instantiateTop t),0,0,?_⟩
    read_pattern
  | forall_distribution _ p q =>
    refine ⟨formula p.abstractFreeTop,formula q.abstractFreeTop,0,0,?_⟩
    read_pattern
  | vacuous_forall s p =>
    refine ⟨formula p,formula (p.weakenFree s).abstractFreeTop,0,0,?_⟩
    read_pattern
  | exists_introduction _ p t =>
    refine ⟨formula (p.instantiateTop t),formula p,0,0,?_⟩
    read_pattern
  | exists_elimination s p q =>
    refine ⟨formula p.abstractFreeTop,formula (q.weakenFree s).abstractFreeTop,formula q,0,?_⟩
    read_pattern
  | equality_substitution _ t u p =>
    refine ⟨term t,term u,formula (p.instantiateTop t),formula (p.instantiateTop u),?_⟩
    read_pattern
  | equality_reflexivity t => refine ⟨term t,0,0,0,?_⟩; read_pattern

end Pattern

/-- An open term is a free variable or an application of the unique
unary function. The inner term will need its own syntax check. -/
def TermHeader (i u : Nat) : Prop :=
  (∃ j, j < i ∧ u = join 1 j) ∨ (∃ t, u = join 2 (join t 0))

/-- In the equality substitution rule the annotation is a formula body. -/
def FormulaHeader (u : Nat) : Prop :=
  ∃ k x, u = join k x ∧ k < 11 ∧ (k < 2 → x = 0)

def Annotation (i k u : Nat) : Prop :=
  ((k = 20 ∨ k = 23) ∧ TermHeader i u) ∨ (k = 25 ∧ FormulaHeader u) ∨
    (¬ (k = 20 ∨ k = 23 ∨ k = 25)) ∧ u = 0

private theorem index_lt {s : lang.SortSymbol} (i : Variable F s) :
    i.index < F.length := by
  induction i with
  | here => exact Nat.succ_pos _
  | there _ ih => exact Nat.succ_lt_succ ih

private theorem emptyArgs (ts : Arguments lang [] F []) : ts = .nil := by
  cases ts
  rfl

theorem term_header {s : lang.SortSymbol} (t : Term lang [] F s) :
    TermHeader F.length (term t) := by
  cases t with
  | bvar v => cases v
  | fvar v => exact .inl ⟨_,index_lt v,rfl⟩
  | app f args =>
    cases args with
    | cons t rest =>
      rw [emptyArgs rest]
      exact .inr ⟨term t,rfl⟩

theorem formula_header {B : SortContext lang} (p : Formula lang B F) :
    FormulaHeader (formula p) := by
  cases p <;> rw [formula] <;> refine ⟨_,_,rfl,by decide,?_⟩ <;> simp

theorem annotation_ok (ax : HilbertBaseAxiom lang a) :
    Annotation F.length (ProofCode.tag ax) (ProofCode.annotation ax) := by
  cases ax
  case forall_specialization t => exact .inl ⟨.inl rfl,term_header t⟩
  case exists_introduction t => exact .inl ⟨.inr rfl,term_header t⟩
  case equality_substitution p => exact .inr (.inl ⟨rfl,formula_header p⟩)
  all_goals exact .inr (.inr ⟨by simp [ProofCode.tag],rfl⟩)

private def termCheck : P :=
  .ex 11 (.either
    (.both (.lt (.var 11) (.var 9)) (.eq (.var 8) (pair (E.lit 1) (.var 11))))
    (.eq (.var 8) (pair (E.lit 2) (pair (E.var 11) (.lit 0)))))

private def formulaCheck : P :=
  .ex 11 (.ex 12 (.both (.eq (.var 8) (pair (E.var 11) (.var 12)))
    (.both (.lt (.var 11) (.lit 11))
      (.imp (.lt (.var 11) (.lit 2)) (.eq (.var 12) (.lit 0))))))

private def isTag (k : Nat) : P := .eq (.var 7) (.lit k)

def annotationCheck : P :=
  .either (.both (.either (isTag 20) (isTag 23)) termCheck)
    (.either (.both (isTag 25) formulaCheck)
      (.both (.neg (.either (isTag 20) (.either (isTag 23) (isTag 25)))) (.eq (.var 8) (.lit 0))))

private theorem termCheck_iff {L : Nat} {ρ : Nat → Nat} (small : ρ 8 < L) :
    termCheck.limited L ρ ↔ TermHeader (ρ 9) (ρ 8) := by
  change (∃ t, t < L ∧ ((t < ρ 9 ∧ ρ 8 = join 1 t) ∨ ρ 8 = join 2 (join t 0))) ↔ _
  constructor
  · rintro ⟨t,_,h | h⟩
    · exact .inl ⟨t,h⟩
    · exact .inr ⟨t,h⟩
  · rintro (⟨t,lo,h⟩ | ⟨t,h⟩) <;> rw [h] at small
    · exact ⟨t,lt_of_le_of_lt (Nat.right_le_pair ..) small,.inl ⟨lo,h⟩⟩
    · exact ⟨t,lt_of_le_of_lt ((Nat.left_le_pair ..).trans (Nat.right_le_pair ..)) small,.inr h⟩

private theorem formulaCheck_iff {L : Nat} {ρ : Nat → Nat} (small : ρ 8 < L) :
    formulaCheck.limited L ρ ↔ FormulaHeader (ρ 8) := by
  change (∃ k, k < L ∧ ∃ x, x < L ∧ ρ 8 = join k x ∧ k < 11 ∧ (k < 2 → x = 0)) ↔ _
  constructor
  · rintro ⟨k,_,x,_,h⟩
    exact ⟨k,x,h⟩
  · rintro ⟨k,x,e,h⟩
    rw [e] at small
    exact ⟨k,lt_of_le_of_lt (Nat.left_le_pair ..) small,x,
      lt_of_le_of_lt (Nat.right_le_pair ..) small,e,h⟩

theorem annotationCheck_iff {L : Nat} {ρ : Nat → Nat} (small : ρ 8 < L) :
    annotationCheck.limited L ρ ↔ Annotation (ρ 9) (ρ 7) (ρ 8) := by
  change (((ρ 7 = 20 ∨ ρ 7 = 23) ∧ termCheck.limited L ρ) ∨
    (ρ 7 = 25 ∧ formulaCheck.limited L ρ) ∨
    (¬ (ρ 7 = 20 ∨ ρ 7 = 23 ∨ ρ 7 = 25)) ∧ ρ 8 = 0) ↔ _
  rw [termCheck_iff small, formulaCheck_iff small]
  rfl

/-- Read the context and conclusion from register 6. The extra copy of
the annotation into register 15 certifies that it fits the search bound
before the result of the bounded annotation test can be negated. -/
def badLogic : P :=
  .both (.lt (.var 7) (.lit 27))
    (.ex 9 (.ex 10 (.both (.eq (.var 6) (pair (E.var 9) (.var 10)))
      (.both (.ex 15 (.eq (.var 15) (.var 8)))
        (.neg (.both (Pattern.select Pattern.logical 27) annotationCheck))))))

def LogicalShape (i f k u : Nat) : Prop :=
  (Pattern.logical k).Matches f ∧ Annotation i k u

/-- Exact scope of the local rejection test. No bound on a hidden
substitution or on the complexity of a formula is assumed. -/
theorem logic_iff {ρ : Nat → Nat} {i f : Nat} (L : Nat) (head : ρ 6 = join i f) :
    badLogic.limited L ρ ↔
      ρ 7 < 27 ∧ i < L ∧ f < L ∧ ρ 8 < L ∧ ¬ LogicalShape i f (ρ 7) (ρ 8) := by
  let scope (n p : Nat) := extend (extend ρ 9 n) 10 p
  change (ρ 7 < 27 ∧ ∃ n, n < L ∧ ∃ p, p < L ∧ ρ 6 = join n p ∧
      (∃ u, u < L ∧ u = ρ 8) ∧ ¬((Pattern.select Pattern.logical 27).limited L (scope n p) ∧
        annotationCheck.limited L (scope n p))) ↔ _
  have ok (k : ρ 7 < 27) (lo : f < L) (small : ρ 8 < L) :
      ((Pattern.select Pattern.logical 27).limited L (scope i f) ∧
        annotationCheck.limited L (scope i f)) ↔ LogicalShape i f (ρ 7) (ρ 8) := by
    rw [Pattern.select_iff _ _ _ _ lo, annotationCheck_iff (ρ := scope i f) small]
    exact and_congr (and_iff_right k) Iff.rfl
  constructor
  · rintro ⟨k,n,hn,p,hp,g,⟨_,hu,rfl⟩,fail⟩
    obtain ⟨rfl,rfl⟩ := join_eq.mp (head.symm.trans g)
    exact ⟨k,hn,hp,hu,fun passed => fail ((ok k hp hu).mpr passed)⟩
  · rintro ⟨k,hi,hf,hu,fail⟩
    exact ⟨k,i,hi,f,hf,head,⟨_,hu,rfl⟩,fun passed => fail ((ok k hf hu).mp passed)⟩

theorem badLogic_safe : Safe T badLogic := by
  intro G b D L ρ node fields hit
  have e := node.symm.trans fields
  rw [tree.eq_def,join_eq] at e
  obtain ⟨small,_,_,_,fail⟩ := (logic_iff L e.1.symm).mp hit
  cases D <;> simp only [join_eq] at e
  case logical_axiom ax =>
    rw [← e.2.1,← e.2.2] at fail
    exact fail ⟨Pattern.logical_matches ax,annotation_ok ax⟩
  all_goals omega

/-- Rule tests and logical axiom tests share a single path certificate. -/
def badLine : P := .either badRule badLogic

theorem badLine_safe : Safe T badLine := badRule_safe.either badLogic_safe

theorem line_rejector : Rejector T (report badLine) := rejector badLine_safe

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath
