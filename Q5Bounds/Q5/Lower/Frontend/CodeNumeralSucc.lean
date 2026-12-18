import Q5Bounds.Q5.Lower.Frontend.CodeNumeralSuccRep
import Q5Bounds.Q5.Lower.Frontend.CodeNumeralQuotient
import Q5Bounds.Q5.Lower.Frontend.CodeNumeralMove

/-! # Closure of the numeral owner under the set-theoretic successor -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive.NumeralSet
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open Line.Ground (old)
open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (nameEquality)
open RawEventualStage (numeralLaw)
open SetArithmetic (two)
open Proof
variable {F G : Ctx} {Γ : Assumptions F}

private theorem pairsAtStep :
    Deduction withGuard (.fromSentence RawRelationCodes.unorderedPairs) 5961 135 := by
  have a : Quot.Compose.Pairs branch 128 :=
    (Quot.Compose.liftPairs .raw pairsStart).weaken _
  have b : Quot.Compose.Pairs localStep 131 :=
    ((Quot.Compose.liftPairs .raw a).weaken _).weaken _
  have c : Quot.Compose.Pairs withGuard 134 :=
    ((Quot.Compose.liftPairs .num b).weaken _).weaken _
  exact c.enlarge le_rfl (by decide)

/-- Use the successor numeral as witness after identifying an arbitrary
member with its numerical representative. -/
theorem successor :
    Deduction branch (ForcedFinish.Link.Accept.Natural.closed top) (2^250) (2^250) := by
  have m := quotient (Γ:=withGuard) (pairsAtStep.enlarge le_rfl (by decide))
    (by decide) (by decide) nextLiteral
  have s := replaceNumeral (Γ:=withGuard) .here (.there arg) (by decide) (by decide) pairsAtStep
    arithmetic .here priorGuard previous nextShape
  exact viaRepresentative (provide nextGuard s m)

end Q5Bounds.Frontend.SetProof.Positive.NumeralSet
end
