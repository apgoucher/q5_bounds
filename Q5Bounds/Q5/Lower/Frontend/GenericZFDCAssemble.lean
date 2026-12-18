import Q5Bounds.Q5.Lower.Frontend.Reflection
import Q5Bounds.Q5.Lower.Frontend.UniformRank
import Q5Bounds.Q5.Lower.UniformBound
import Q5Bounds.Q5.Lower.UniformCost

/-! # Export from an arbitrary list of graph tests

The case split only uses the opened input and the rejection hypothesis.
It leaves every graph test available to the proof of the positive case.
-/
namespace Q5Bounds.Frontend.Uniform.General
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open GraphSetup (names)
open GuardedInput (Relation statement)
open Proof
open private split heightIntro height_split from Q5Bounds.Q5.Lower.Frontend.Uniform
open private rank_split rank_intro_step rank_terminal viaEquality
  from Q5Bounds.Q5.Lower.Frontend.UniformRank

abbrev context (ts : List GraphKit.Test) (a : Table) : Assumptions inputScope :=
  noRejection a :: guard.instantiateTop input ::
    liftHyps .num (assumptions (GraphKit.standard ts))

abbrev Body (ts : List GraphKit.Test) (R : Relation) :=
  Proof (assumptions (GraphKit.standard ts)) (raise (statement R) names)

def assemble (ts : List GraphKit.Test) (a b : Table)
    (valid : Proof (context ts a) (accepted b)) :
    Body ts (.existsE .num (a.disj b)) := by
  apply Proof.allIBound
  apply Proof.intro
  exact split guard (atInput a) (atInput b) input (.hyp .here) valid

theorem height_assemble (ts : List GraphKit.Test) (a b : Table)
    (valid : Proof (context ts a) (accepted b)) :
    (assemble ts a b valid).height = max valid.height 11 + 5 := by
  unfold assemble
  refine Eq.trans (Proof.height_allIBound _) ?_
  refine Eq.trans (congrArg Nat.succ (heightIntro _)) ?_
  exact congrArg (fun k : Nat => k + 2) (height_split guard (atInput a) (atInput b) input
    (Γ := liftHyps .num (assumptions (GraphKit.standard ts))) valid)

theorem rank_assemble (ts : List GraphKit.Test) (a b : Table)
    (valid : Proof (context ts a) (accepted b)) :
    (assemble ts a b valid).rank ≤
      max valid.rank (max 11 (max (formulaRank a) (formulaRank b)) + 5) := by
  have step := rank_split guard (atInput a) (atInput b) input
    (Γ := liftHyps .num (assumptions (GraphKit.standard ts))) valid
  rw [rank_atInput,rank_atInput,show formulaRank guard = 11 from rfl] at step
  unfold assemble
  refine (rank_allIBound _).le.trans (max_le ?_ ?_)
  · refine (rank_intro_step _).le.trans (max_le step ?_)
    exact ((Nat.le_add_right _ 2).trans (rank_terminal a b)).trans (le_max_right ..)
  · rw [← formulaRank_open]
    refine viaEquality ?_ ((rank_terminal a b).trans (le_max_right ..))
    rfl

variable {ts : List GraphKit.Test} {R : Relation}

def script (body : Body ts R) : Fixed.Proof (Fixed.setup ts) R := body.finish.emit

theorem script_cost (body : Body ts R) {L : Nat} (room : 32 ≤ L)
    (fit : GraphKit.size (GraphKit.standard ts) ≤ L)
    (rank : body.rank ≤ L) (height : body.height ≤ L) :
    RawKernel.cost (script body) ≤ Replay.localLimit L - 6 := by
  have test := GraphKit.rank_le (GraphKit.standard ts)
  have numeral : formulaRank FiniteTest.numeralLaw ≤ 32 := by decide
  have paid := rank_finish body rank ((Nat.le_of_succ_le test).trans fit) (numeral.trans room)
  refine body.finish.cost_emit.trans ?_
  rw [budget,height_finish]
  have := Fixed.margin L
  omega

end Q5Bounds.Frontend.Uniform.General
