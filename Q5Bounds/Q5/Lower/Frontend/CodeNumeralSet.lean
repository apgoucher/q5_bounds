import Q5Bounds.Q5.Lower.Frontend.CodeNumeralSetIssue
import Q5Bounds.Q5.Lower.Frontend.CodeNumeralSetGuard

/-! # All numerical names lie below the graph's first node

The added cutoff in the descriptor is discharged using the numerical
clause of the initial graph facts and the literal equality in the name. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive.NumeralSet
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction hiding below
open Line.Ground (old)
open RawAccessibleNames (guard)
open Proof
open Source.Forcing.Realize.Critical
variable {F G : Ctx} {Γ : Assumptions F}

open Uniform (inputScope)
open private CodeInduction.Quot.fwd CodeInduction.Quot.iffIntro
  from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

abbrev owner := bounded :: liftHyps .raw context
abbrev testScope := liftHyps .raw owner
abbrev values := desc (.raw :: inputScope)
abbrev child : Form (.raw :: .raw :: inputScope) := member top (old top)
abbrev prior := below top node

private theorem atNumeral :
    Deduction (literal .here :: liftHyps .num (values :: testScope))
      (prior.weakenFree Kind.num) 5961 128 := by
  let Δ := literal .here :: liftHyps .num (values :: testScope)
  have w : Deduction Δ (literal .here) 0 0 := .hyp .here
  have n := ((((((initialFacts.right.right.lift .raw).weaken bounded).lift .raw).weaken
    values).lift .num).weaken (literal .here))
  have k : Deduction Δ (below (name .here) (node.weakenFree Kind.num)) 5961 120 := by
    apply (n.allEBound (number .here)).enlarge <;> decide +kernel
  let z : Raw (.num :: .raw :: .raw :: inputScope) := .fvar (.there .here)
  have r : Deduction Δ (.equal z z) 0 0 := ⟨Proof.eqRefl _,le_rfl,le_rfl⟩
  have e : Deduction Δ (.equal (name .here) z) 32 4 :=
    (w.right.eqSubstBound (.equal (.bvar .here) (.fvar (.there .here))) r).enlarge
      (of_decide_eq_true rfl) (by decide)
  let p := below (top : Raw (.raw :: .num :: .raw :: .raw :: inputScope))
    (old (node.weakenFree Kind.num))
  apply (e.eqSubstBound p.abstractFreeTop k).enlarge <;> decide +kernel

private theorem belowNode : Deduction (values :: testScope) prior 5961 132 := by
  have d : Deduction (values :: testScope) values 0 0 := .hyp .here
  apply (d.exE (b:=literal .here) (q:=prior) atNumeral).enlarge <;> decide +kernel

private theorem simplify : Deduction owner (members top) 5961 150 := by
  have a : Deduction owner bounded 0 0 := .hyp .here
  have t : Deduction testScope (child.iff (prior.conj values)) 64 2 := by
    unfold bounded at a
    apply (Local.Owner.opened a).enlarge <;> decide +kernel
  have f : Deduction (child :: testScope) values 100 8 := by
    apply (((CodeInduction.Quot.fwd t).weaken child).mp (.hyp .here)).right.enlarge
      <;> decide +kernel
  have i : Deduction (values :: testScope) values 0 0 := .hyp .here
  have b : Deduction (values :: testScope) child 5961 140 := by
    apply ((t.backward.weaken values).mp (belowNode.andI i)).enlarge <;> decide +kernel
  apply (CodeInduction.Quot.iffIntro f.intro b.intro).allI.enlarge <;> decide +kernel

def result (F : Ctx) : Form F :=
  (members top).existsFreeTop Kind.raw

theorem ground : Deduction context (result inputScope) 5961 156 := by
  obtain ⟨w,r,t⟩ := simplify
  have a : Deduction owner ((result inputScope).weakenFree Kind.raw) 5961 151 := by
    refine ⟨w.exIHere,?_,?_⟩
    · erw [rank_exIHere]
      exact max_le r (by decide +kernel)
    · erw [height_exIHere]; exact Nat.succ_le_succ t
  apply (allocate.exE (q:=result inputScope) (b:=bounded) a).enlarge <;> decide +kernel

theorem atSetup : Deduction ForcedFinish.start (result ForcedFinish.base) 5961 166 := by
  have a := Local.Vacant.inSetup ground
  simp only [Telescope.lift] at a
  exact a

open ForcedFinish (base)
open private Positive.closedRank from Q5Bounds.Q5.Lower.Frontend.CodePositiveOmega

private theorem sliceRank : formulaRank (slice base) ≤ 32768 := by
  have c := Positive.closedRank (top : Raw (.raw :: base))
  have n := namesRank (top : Raw (.raw :: base))
  simp only [slice,formulaRank,rank_guard]; omega

private theorem pack (h : Deduction branch (closed top) (2^252) (2^252)) :
    Deduction branch (slice base) (2^252) (2^252+4) := by
  apply (accessible.andI (h.andI names)).enlarge
  · have c := Positive.closedRank (top : Raw (.raw :: base))
    have n := namesRank (top : Raw (.raw :: base))
    simp only [formulaRank,rank_guard]; omega
  · decide

theorem fromClosed (h : Deduction branch (closed top) (2^252) (2^252)) :
    Deduction ForcedFinish.start (omegaSet base) (2^253) (2^253-1) := by
  obtain ⟨w,r,t⟩ := pack h
  have a : Deduction branch ((omegaSet base).weakenFree Kind.raw) (2^252) (2^252+5) := by
    refine ⟨w.exIHere,?_,?_⟩
    · erw [rank_exIHere]
      have := sliceRank
      simp only [sortRank]; omega
    · erw [height_exIHere]; exact Nat.succ_le_succ t
  apply (atSetup.exE (b:=members top) (q:=omegaSet base) a).enlarge _ (by decide)
  have m := membersRank (top : Raw (.raw :: base))
  have s := sliceRank
  simp only [omegaSet,formulaRank_ex,sortRank]; omega

end Q5Bounds.Frontend.SetProof.Positive.NumeralSet
end
