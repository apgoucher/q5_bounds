import Q5Bounds.Q5.Lower.Frontend.CodeOwnerSpecialise
import Q5Bounds.Q5.Lower.Frontend.CodeRankExclude

/-! # Eliminate quotient membership at an empty owner -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Vacant
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)
open Owner (S B)
open RawMemberRepresentative (quotientMember)
open RawBisimulation (binary equalityPattern)
open RawEventualHeredity (relation)

private abbrev rawTest : Desc B :=
  .rel .member (.cons (.bvar .here) (.cons ((old top).weakenBound Kind.raw) .nil))

private def eqTest : Desc B :=
  (binary (B := [.raw,.raw,.raw]) (equalityPattern relation)
    (.bvar (.there .here)) (.bvar .here)).substitute
      (.map (VariableSubstitution.liftBound Kind.raw
        (VariableSubstitution.cons top (VariableSubstitution.cons (old top) VariableSubstitution.empty)))
        (VariableSubstitution.weakenBound (σ := language) Kind.raw VariableSubstitution.empty))

private theorem unpack : quotientMember (top : Raw B) (old top) =
    Formula.existsE Kind.raw (rawTest.conj eqTest) := rfl

open private Q5Bounds.Q5.Lower.GraphKit.ambient_rank from Q5Bounds.Q5.Lower.GraphExistence

private theorem memberCost : formulaRank (quotientMember (top : Raw B) (old top)) ≤ 18 :=
  Q5Bounds.Q5.Lower.GraphKit.ambient_rank (.mem 0 1 : HF.Formula 2)
    (SetArithmetic.two (top : Raw B) (old top))

private theorem wrap {P : Form B} (k : formulaRank P ≤ 18)
    (d : Deduction (liftHyps .raw here) (P.imp .falsum) 100 12) :
    Deduction here (((guard top).imp (P.imp .falsum)).forallFreeTop Kind.raw) 100 15 := by
  apply (d.weaken (guard top)).intro.allI.enlarge
  · have g : formulaRank (guard (top : Raw B)) ≤ 11 := by decide
    simp only [formulaRank]
    omega
  · decide

private theorem price {P : Form B} (m : formulaRank P ≤ 18) :
    formulaRank (((guard top).imp (P.imp .falsum)).forallFreeTop Kind.raw : Form S) ≤ 100 := by
  have g : formulaRank (guard (top : Raw B)) ≤ 11 := by decide
  simp only [formulaRank_all,formulaRank]
  omega

theorem noQuotientRank : formulaRank noQuotient ≤ 100 := price memberCost

theorem vacant : Deduction here noQuotient 100 15 := by
  have no : Deduction (liftHyps .raw here)
      ((quotientMember top (old top)).imp .falsum) 100 12 := by
    rw [unpack]
    apply without
    · have h := memberCost
      rw [unpack,formulaRank] at h
      exact (le_max_right ..).trans h
    · exact law.lift .raw
  exact wrap memberCost no

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Vacant
