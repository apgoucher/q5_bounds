import Q5Bounds.Q5.Lower.Frontend.CodeSiteParseCommon
import Q5Bounds.Q5.Lower.Frontend.CodeSiteParseCancel
import Q5Bounds.Q5.Lower.Frontend.CodeSiteSeedBase

/-! # Parsing the accepted input at the actual decoder site

A positive common multiple and cancellation give a singleton path to
the root. The number seed and two fixed separation laws are the only
additional assumptions. They are supplied at the chosen condition
by `Joint.Lookup.seedFacts` in `CodeSiteSeed`.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Parse
open LaverWA0
open CodeInduction DecoderArithmetic
open Search.Reflection.Operation.Forward

/-- The first field of the lookup plan that requires a deduction.
Any other laws for tables or the final comparison can be present in Λ. -/
theorem derive {Λ : List (HF.Formula 1)} (inc : ∀ u ∈ extras, u ∈ Λ) :
    Children.D (inputs (DecoderLookup.inputs ++ Joint.Mono.inputs ++ Λ))
      (telescope 1 3 parsed) stageCost := by
  obtain ⟨A,F⟩ := basis inc
  let Δ := DecoderLookup.inputs ++ Joint.Mono.inputs ++ Λ
  have keep : ∀ u ∈ Δ, u ∈ inputs Δ := fun _ h => .tail _ (.tail _ h)
  have paid : Order.closed 1 (RawSeparate.sepF test) ∈ Δ :=
    List.mem_append_right _ (inc _ (.tail _ (.tail _ List.mem_cons_self)))
  apply Unpair.Ground.parseFromTwo F
  · exact ((common A paid).weaken keep).enlarge (by decide) (by decide)
  · exact ((cancel A).weaken keep).enlarge (by decide) (by decide)

/-- No parse-specific hypothesis is needed beyond the supplied arithmetic. -/
theorem forExtras :
    Children.D (inputs (DecoderLookup.inputs ++ Joint.Mono.inputs ++ extras))
      (telescope 1 3 parsed) stageCost :=
  derive (fun _ h => h)

end Q5Bounds.Frontend.SetProof.Prepared.Parse
end
