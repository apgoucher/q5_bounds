import Q5Bounds.Q5.Lower.Frontend.CodeCheckEmpty
import Q5Bounds.Q5.Lower.Frontend.CodeFamilyBase
import Q5Bounds.Q5.Lower.Frontend.CodeCheckRankLevels

/-! # The empty member of the separated check domain

Choose an empty a from the inductive seed. Extensionality shows that
a is a number, so a ∈ W. The level at the regular stage contains a.
The singleton check graph thus supplies a check in L. The family
membership rule combines this with the inclusion and uniqueness clauses
to place a in D, witnessing the first inductiveness clause.

The membership rule gives height 2^243+200. The existential costs 36
more and the choice of a from the seed costs another 48. These fit the
allowance 2^243+512.
 -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckEmpty
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Force (Pf pad)
open Order.Compose (Goal done)
open CheckSeparation
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n : Nat} {Γ : List (HF.Formula n)} {a D L W κ : Fin n}

/-- Witness the check in the same level as the empty set. -/
theorem inLevel (E : Order.EqEnv Γ) (P : Order.pairLaw n ∈ Γ)
    (h : Pf Γ (empty a) 24) (l : Pf Γ (.mem a L) (2^100+176)) :
    Pf Γ (hasCheck L a) (2^220) := by
  have v : Goal Γ (hasCheck L a) (2^100+212) := by
    refine Goal.witness a ?_
    rw [Line.rename_and,renCheck,rename]
    exact (done l).leftRight (done (check E P h))
  apply pad (v ?_) (by decide)
  simp only [hasCheck,depth_ex,depth_and,depth,checkHeight]
  decide

/-- The seed and level laws supply the initial member of D. -/
theorem base (s : Family.Laws Γ) (F : CheckRank.Frame Γ κ L) (num : Pf Γ (numbers W) 48)
    (desc : Pf Γ (describe .domain W W L D) 0) : Pf Γ (NumberCases.baseAt D) (2^243+512) := by
  refine pad (Atoms.Equation.openOne (q:=NumberCases.baseAt D) (e:=2^243+236)
    (NumberCases.obtainZero s.nums.seed) (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_)
    (by decide)
  intro Δ i z
  have h := pad z (show 0 ≤ 24 by decide)
  have k := s.map i
  have l := inLevel k.nums.eq k.pair h ((F.map i).emptyMember h)
  have m := k.member (carryNumbers i num) (k.nums.isZeroNumber h) l (carryDescription i desc)
  change Pf Δ (NumberCases.baseAt D.succ) (2^243+236)
  refine Goal.witness 0 ?_ (of_decide_eq_true rfl)
  exact (done h).leftRight (done m)

end Q5Bounds.Frontend.SetProof.Decide.CheckEmpty
end
