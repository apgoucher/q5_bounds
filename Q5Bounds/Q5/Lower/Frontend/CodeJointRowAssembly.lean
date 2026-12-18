import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstDischarge
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableClients
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCounter30
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryRows29
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstRows
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingBuild
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryChecks
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissing
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacRows
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflSubstitution
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflQuery
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialQuery
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecial
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacClose
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicRefl
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicChecked
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicFunding
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportAssemble
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportSharedMP
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportPositive
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailScanner
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportNegative
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagReadProduct
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagWrite
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagValueTest
import Q5Bounds.Q5.Lower.Frontend.CodeJointDecoderRows
import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderGround
import Q5Bounds.Q5.Lower.Frontend.CodeRowPropConvert
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryGeneralize
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachCancel
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagInjective
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPSmaller

/-! # Final proof-row inputs after the two histories have been compared -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open LaverWA0

open Source.Forcing.Arithmetic.Test (numeralF)
open Children (D bindSlots)
open Recognize (budget move)

open MP (laws)

theorem checkedScan : Probe.Shared := Trail.scanner Flag.arithmetic

theorem checkedTags : TagReport laws := Probe.Shared.tags checkedScan

/-- The same search handles the bad-implication branch. The arithmetic
path extension and the comparison of the two histories have no external
premises here. -/
theorem checkedMP : D (.eq 5 3 :: tableOf laws)
    (Recognize.twoChildren Recognize.site 10 9 7) budget :=
  let checks : Probe.MPAtoms :=
    ⟨@Probe.Assembly.positiveHeader,@Probe.Assembly.positivePayload,@Probe.rejectImplication⟩
  MP.Witness.fromChecks MP.Witness.Reach.extendHistory
    (Probe.Shared.mp checkedScan checks.localMP) MP.Tag.Shell.verified

/-- Every propositional schema uses the circuit extracted from the
actual syntax tree, including repeated occurrences. -/
theorem checkedProp (i : Nat) (hi : i < 20) :
    D (numeralF 5 i :: tableOf registered)
      (move (Propositional.test Propositional.Layout.canonical i)) budget :=
  withLaws reorder (Propositional.toTest hi (Probe.Logic.checkedCircuit checkedScan additional hi))

abbrev QuantRow (i : Nat) := D (numeralF 5 (20+i) :: tableOf registered)
    (move (bindSlots 8 (Quantified.matrix i))) budget

theorem checkedDistribution : QuantRow 1 :=
  withLaws reorder (Probe.Logic.checkedDistribution checkedScan additional)

theorem checkedReflexivity : QuantRow 6 := by
  refine withLaws reorder (Probe.Logic.checkedTagged checkedScan (i:=6) (by decide) ?_)
  intro n Γ f e paid test tag X Y Z W h
  exact Probe.Logic.reflexivity h e (paid.tests _ List.mem_cons_self)

/-- All seven logical rows, including substitution under binders. -/
theorem DecoderChecks.quant (i : Nat) (hi : i < 7) : QuantRow i := by
  have sub : Probe.Logic.Special.Substitute additional :=
    Probe.Logic.Special.Alignment.fromCounter (Probe.Logic.Special.Counter.tables
      Probe.Logic.Special.Counter.checkedRows)
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact withLaws reorder (Probe.Logic.Special.checked20 checkedScan
      (Probe.Logic.Special.fromSubstitute sub (.inl rfl)))
  · exact checkedDistribution
  · exact withLaws reorder (Probe.Logic.Vac.close22 checkedScan
      (Probe.Logic.Vac.stableOfScan Probe.Logic.Vac.checkedRows (.inl rfl)))
  · exact withLaws reorder (Probe.Logic.Special.checked23 checkedScan
      (Probe.Logic.Special.fromSubstitute sub (.inr rfl)))
  · exact withLaws reorder (Probe.Logic.Vac.close24 checkedScan
      (Probe.Logic.Vac.stableOfScan Probe.Logic.Vac.checkedRows (.inr rfl)))
  · refine withLaws reorder (Probe.Logic.checkedTagged checkedScan (i:=5) (by decide) ?_)
    intro n Γ f e paid test tag X Y Z W h
    exact Probe.Logic.substitution List.mem_cons_self
      (Probe.Logic.Equal.fromSubstitute sub) e paid test tag h
  · exact checkedReflexivity

open Search.Reflection.Operation.Forward.Joint

/-- The decoder tests require no extra row certificates. In particular,
the vector used by tag 31 need not have externally standard length. -/
theorem DecoderChecks.tests : TestsFor registered :=
  let counter : Unary.Alignment.Countertables := Probe.One.Counter.checkedRows
  let unary : Unary.Comparisons :=
    ⟨Unary.Generalization.fromCountertables counter,
     Unary.Weaken.fromCountertables counter,
     Unary.Subst.fromCountertables Probe.One.Counter.Sub.actualSubstitution⟩
  let u := unary.transfers.tests checkedScan
  let mp := fun p h => retainLookup p (includeMP p h)
  ⟨Mono.reportIncl mp checkedTags, withLaws mp checkedMP,
    u.1, u.2.1, u.2.2, checkedProp, DecoderChecks.quant⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
