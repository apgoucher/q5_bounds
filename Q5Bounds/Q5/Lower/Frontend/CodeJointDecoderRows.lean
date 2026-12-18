import Q5Bounds.Q5.Lower.Frontend.CodeJointRegistration

/-! # Using the decoder registrations in the final row

The input plan has already installed the eleven decoder tests. Their
filter laws lie behind the image and monotonicity laws in the base
list. Only additional tests need to be registered by the caller.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0
open GraphKit (depth)
open CodeInduction

variable {ps : List (HF.Formula 5)} {Ω : List (HF.Formula 1)}

theorem retainDecoderTests (ps : List (HF.Formula 5)) (Ω : List (HF.Formula 1)) :
    ∀ p ∈ (DecoderLookup.tests ++ ps) ++ [Mono.test],
      closedAtInput (Filter.law p) ∈ baseList (Mono.Extra.install ps Ω) := by
  rw [List.append_assoc]
  intro p hp
  rcases List.mem_append.mp hp with k | k
  · exact .tail _ (.tail _ (DecoderLookup.supplied (Mono.Extra.install ps Ω) p k))
  exact retainTests ps Ω p k

theorem withDecoderTests (s : ∀ p ∈ ps, depth p ≤ 210)
    (i : Nonempty (Plan (Mono.Extra.install ps Ω)))
    (o : Orders (Joint.augment (baseList (Mono.Extra.install ps Ω))))
    (tests : Row.Rejection.TestsFor (rows (DecoderLookup.tests ++ ps))) :
    SetupProofs (withCollection (base (full (Joint.augment
      (baseList (Mono.Extra.install ps Ω))))))
      (Mono.Extra.row ((DecoderLookup.tests ++ ps) ++ [Mono.test])) := by
  obtain ⟨p⟩ := i
  have t := tests.remaining
  rw [openedRows] at t
  refine Mono.Extra.assemble ?_ (retainDecoderTests ps Ω) (p.complete o) o t
  rw [List.append_assoc]
  intro u hu
  rcases List.mem_append.mp hu with j | j
  · exact (DecoderLookup.small j).trans (by decide)
  rcases List.mem_append.mp j with k | k
  · exact s _ k
  obtain rfl := List.mem_singleton.mp k
  exact DecoderArithmetic.Monotone.small

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
end
