import Q5Bounds.Q5.Lower.Frontend.Uniform

/-!
# Rank of the numerical tests

The graph of a term has rank at most two. Each intermediate value
is introduced by a bounded existential and a conjunction. Neither
operation increases the rank, no matter how large the term is.
Only the logical structure of the two tests needs to be counted.
-/
namespace Q5Bounds.Frontend.Uniform
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open NumericalEndpoint (translate)
open MoveLive (formulaRank)
open MatrixEval (P E Op Arg)
open MatrixEval.Limited

/-- Structural charge computed before bounded arithmetic compilation. -/
def testDepth : P → Nat
  | .eq .. | .lt .. => 2
  | .both p q | .either p q => max (testDepth p) (testDepth q)
  | .neg p => testDepth p + 1
  | .imp p q | .iff p q => max (testDepth p) (testDepth q) + 2
  | .all _ p => testDepth p + 4
  | .ex _ p => testDepth p

variable {B : SortContext sig}

private def charge (p : Form B) := formulaRank (translate p)

private theorem conjunction (p q : Form B) :
    charge (p.conj q) = max (charge p) (charge q) := rfl

private theorem disjunction (p q : Form B) :
    charge (p.disj q) = max (charge p) (charge q) := rfl

private theorem implication (p q : Form B) :
    charge (p.imp q) = max (charge p) (charge q + 1) + 1 := rfl

private theorem biconditional (p q : Form B) :
    charge (p.iff q) = max (max (charge p) (charge q + 1) + 1)
      (max (charge q) (charge p + 1) + 1) := rfl

private theorem negation (p : Form B) : charge p.neg = charge p + 1 := rfl

private theorem exRank (t : Arg B) (p : Form (N :: B)) :
    charge (exLt t p) = charge p := by
  change max 0 (max 0 (charge p)) = _
  simp

private theorem allRank (t : Arg B) (p : Form (N :: B)) :
    charge (allLt t p) = charge p + 4 := by
  change max 0 (charge p + 1) + 1 + 2 = _
  rw [Nat.zero_max]

private theorem opRank (x y z : Arg B) (op : Op) : charge (operation x y z op) ≤ 2 := by
  cases op
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact le_rfl

private theorem graphRank (e : E) (ρ : Nat → Arg B) (z : Arg B) :
    charge (graph ρ z e) ≤ 2 := by
  induction e generalizing B with
  | var | lit => exact Nat.zero_le _
  | bin op x y ih jh =>
    rw [graph,exRank,conjunction,exRank,conjunction]
    exact max_le (ih ..) (max_le (jh ..) (opRank ..))

private theorem compareRank (ρ : Nat → Arg B) (x y : E) (lt : Bool) :
    charge (compareAt ρ x y lt) ≤ 2 := by
  rw [compareAt,exRank,conjunction,exRank,conjunction]
  refine max_le (graphRank ..) (max_le (graphRank ..) ?_)
  cases lt <;> exact Nat.zero_le _

theorem compile_rank (p : P) (L : Arg B) (ρ : Nat → Arg B) :
    formulaRank (translate (compile L ρ p)) ≤ testDepth p := by
  change charge _ ≤ _
  induction p generalizing B with
  | eq | lt => exact compareRank ..
  | both p q ih jh => rw [compile,conjunction,testDepth]; exact max_le_max (ih ..) (jh ..)
  | either p q ih jh => rw [compile,disjunction,testDepth]; exact max_le_max (ih ..) (jh ..)
  | neg p ih => rw [compile,negation,testDepth]; exact Nat.add_le_add_right (ih ..) _
  | all i p ih => rw [compile,allRank,testDepth]; exact Nat.add_le_add_right (ih ..) _
  | ex i p ih => rw [compile,exRank,testDepth]; exact ih ..
  | imp p q ih jh =>
    rw [compile,implication,testDepth]
    have a := ih L ρ
    have b := jh L ρ
    omega
  | iff p q ih jh =>
    rw [compile,biconditional,testDepth]
    have a := ih L ρ
    have b := jh L ρ
    omega

theorem table_rank (p : P) : formulaRank (table p) ≤ testDepth p := compile_rank ..

theorem depth_check : testDepth MatrixEval.check = 28 := rfl

theorem check_rank : formulaRank (table MatrixEval.check) ≤ 28 :=
  (table_rank _).trans depth_check.le

/-- A local bound suffices for both sides of the verifier. The constant
33 is the charge for the fixed evaluation-table test plus the five
levels used in the combination of its two outcomes. -/
theorem test_bound_at {bad : P} {L : Nat} (room : 33 ≤ L) (small : testDepth bad + 5 ≤ L) :
    max 11 (max (formulaRank (table bad)) (formulaRank (table MatrixEval.check))) + 5 ≤ L := by
  have a := table_rank bad
  have b := check_rank
  omega

end Q5Bounds.Frontend.Uniform
