import Q5Bounds.Q5.Lower.CodeLength
import Q5Bounds.Q5.Lower.LineCode
import Q5Bounds.Q5.Lower.MatrixCode

/-! # Passing the proof to a single guarded program

The input records the original numerical matrix as well as the proof of
its pure set-theoretic translation. Each line carries its free context
length, its conclusion, a rule tag and the additional data for that rule.
A term for a vacuous specialisation is still recorded.
-/

namespace Q5Bounds.Q5.Lower.ProofCode
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)
open CodePair (join step mono bound)

variable {F : SortContext lang} {a : OpenFormula lang F} {T : Theory lang} {p : Matrix}

def tag : HilbertBaseAxiom lang a → Nat
  | .implication_distribution .. => 0
  | .self_implication .. => 1
  | .weakening .. => 2
  | .contradiction .. => 3
  | .classical .. => 4
  | .explosion .. => 5
  | .case_analysis .. => 6
  | .truth_intro => 7
  | .falsum_elimination .. => 8
  | .negation_intro .. => 9
  | .negation_elimination .. => 10
  | .conjunction_intro .. => 11
  | .conjunction_elim_left .. => 12
  | .conjunction_elim_right .. => 13
  | .disjunction_intro_left .. => 14
  | .disjunction_intro_right .. => 15
  | .disjunction_elimination .. => 16
  | .biconditional_intro .. => 17
  | .biconditional_elim_left .. => 18
  | .biconditional_elim_right .. => 19
  | .forall_specialization .. => 20
  | .forall_distribution .. => 21
  | .vacuous_forall .. => 22
  | .exists_introduction .. => 23
  | .exists_elimination .. => 24
  | .equality_substitution .. => 25
  | .equality_reflexivity .. => 26

def annotation : HilbertBaseAxiom lang a → Nat
  | .forall_specialization _ _ t | .exists_introduction _ _ t => LineCode.term t
  | .equality_substitution _ _ _ q => LineCode.formula q
  | _ => 0

def tree {F : SortContext lang} {a : OpenFormula lang F} (D : HilbertDerivation T F a) : Nat :=
  join (join F.length (LineCode.formula a)) <|
    match D with
    | .logical_axiom i => join (tag i) (annotation i)
    | .theory_axiom _ => join 27 0
    | .modus_ponens l r => join 28 (join (tree l) (tree r))
    | .forall_generalization l => join 29 (tree l)
    | .free_strengthening l => join 30 (tree l)
    | .free_substitution ρ l => join 31 (join (LineCode.subst ρ) (tree l))

def input (D : Request T p) := join (MatrixCode.encode p) (tree D)

private theorem merge {i j x y : Nat} (l : x ≤ bound i) (r : y ≤ bound j) :
    join x y ≤ bound (max i j + 2) :=
  CodePair.step (l.trans (mono (Nat.le_max_left i j))) (r.trans (mono (Nat.le_max_right i j)))

private theorem tag_le (i : HilbertBaseAxiom lang a) : tag i ≤ bound 26 := by
  apply le_trans _ (CodePair.self 26)
  cases i <;> rw [tag] <;> decide

private theorem annotation_le (i : HilbertBaseAxiom lang a) :
    annotation i ≤ bound (16*(annotationSize i+1)) := by
  cases i <;> first
    | exact LineCode.formula_bound _
    | exact LineCode.term_bound _
    | exact Nat.zero_le _

private theorem head_le (a : OpenFormula lang F) :
    join F.length (LineCode.formula a) ≤ bound (max F.length (16*(formulaSize a + 1))+2) :=
  merge (CodePair.self _) (LineCode.formula_bound _)

theorem small (D : HilbertDerivation T F a) : tree D ≤ bound (64 * (proofSize D + 1)) := by
  induction D with
  | logical_axiom i =>
    rw [tree,proofSize]
    exact (merge (head_le _) (merge (tag_le i) (annotation_le i))).trans (mono (by omega))
  | theory_axiom _ =>
    rw [tree,proofSize]
    exact (merge (head_le _) (merge (CodePair.self _) (CodePair.self _))).trans (mono (by omega))
  | modus_ponens l r ih jh =>
    rw [tree,proofSize]
    exact (merge (head_le _) (merge (CodePair.self _) (merge ih jh))).trans (mono (by omega))
  | forall_generalization _ ih | free_strengthening _ ih =>
    rw [tree,proofSize]
    exact (merge (head_le _) (merge (CodePair.self _) ih)).trans (mono (by omega))
  | free_substitution ρ _ ih =>
    rw [tree,proofSize]
    exact (merge (head_le _) (merge (CodePair.self _)
      (merge (LineCode.subst_bound ρ) ih))).trans (mono (by omega))

theorem input_le (hp : RawEndpoint.Bounded p) (D : Request T p) :
    input D ≤ expand (proofSize D) :=
  CodePair.fits D (MatrixCode.small hp D) ((small D).trans (mono (by omega)))

end Q5Bounds.Q5.Lower.ProofCode
