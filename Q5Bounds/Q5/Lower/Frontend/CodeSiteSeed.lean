import Q5Bounds.Q5.Lower.Frontend.CodeJointLookup
import Q5Bounds.Q5.Lower.Frontend.CodeSiteSeedLaws

/-! # The arithmetic seed and the two extra separations at the chosen decoding site

The seed follows from the existing collection interpretation at every condition.
The two separation formulas use the same selected condition as the other
lookup tests, so their proofs can be appended directly to the local context. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

namespace Prepared.Parse

theorem extrasSmall : ∀ u ∈ extras, depth u ≤ 2^246 := by
  intro u hu
  simp only [extras,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · rw [closedAtInput,depth_rename,NumberSetup.seedDepth]
    decide
  · rw [closedAtInput,depth_rename,DecoderLookup.mpClosed]
    decide
  · have e := Search.Reflection.Operation.Forward.Joint.Mono.Extra.depthSeparation test
    rw [Order.closed,depth_rename] at e
    rw [closedAtInput,depth_rename,e]
    have := testDepth
    omega
end Prepared.Parse

namespace Search.Reflection.Operation.Forward.Joint.Lookup
variable {Ω : List (HF.Formula 1)} {R : HF.Formula 6}

theorem seedAt (Ω : List (HF.Formula 1)) (R : HF.Formula 6) :
    Pf (Prepared.localAt (Operation.theory (Joint.full Ω)) R)
      (tr Prepared.location 0 Prepared.checkSlots (closedAtInput NumberSetup.seed)) floorHeight := by
  rw [closedAtInput,Force.trRename,show Prepared.checkSlots ∘ Fin.elim0 = Fin.elim0
    from funext fun i => i.elim0]
  let Λ := Operation.theory (Joint.full Ω)
  have i := Select.localExtension Λ R
  exact Force.pad (ForcedUnique.seed (collectionInputs (base (Joint.full Ω))) i 0) (by decide)

theorem seedFacts (o : Orders (Joint.augment (baseList Ω)))
    (mp : closedAtInput (Filter.law DecoderLookup.mpTest) ∈ Ω)
    (test : closedAtInput (Filter.law Prepared.Parse.test) ∈ Ω)
    (sm : depth R ≤ 2^252) :
    ∀ u ∈ Prepared.Parse.extras, Pf (Prepared.localAt (target Ω) R)
      (tr Prepared.location 0 Prepared.checkSlots u) floorHeight := by
  have keep : ∀ u ∈ Ω, u ∈ Joint.augment (baseList Ω) :=
    fun _ h => .tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ h))))
  intro u hu
  simp only [Prepared.Parse.extras,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · exact seedAt (Joint.augment (baseList Ω)) R
  · exact Force.pad (o.separateLocal (DecoderLookup.mpDepth.le.trans (by decide)) (keep _ mp) sm) (by decide)
  · exact Force.pad (o.separateLocal (Prepared.Parse.testDepth.trans (by decide)) (keep _ test) sm) (by decide)

end Search.Reflection.Operation.Forward.Joint.Lookup
end Q5Bounds.Frontend.SetProof
end
