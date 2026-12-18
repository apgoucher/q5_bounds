import Q5Bounds.Q5.Lower.Frontend.CodeJointAdjoin
import Q5Bounds.Q5.Lower.Frontend.CodeSiteSeed

/-! # Adjunction at the selected decoding condition

The diagram stores the header at a key outside its ordinary region.
To separate on a domain which includes this one extra pair, retain
the existing forced adjunction law in the local decoder assumptions.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
open private Prepared.fiveFields from Q5Bounds.Q5.Lower.Frontend.CodePrepared
open private Prepared.bearingSize from Q5Bounds.Q5.Lower.Frontend.CodePreparedForce

def decoderExtras := closedAtInput adjoinF :: Prepared.Parse.extras

theorem decoderExtrasSmall : ∀ u ∈ decoderExtras, depth u ≤ 2^246 := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · rw [closedAtInput,depth_rename]
    decide +kernel
  exact Prepared.Parse.extrasSmall _ hu

theorem decoderFacts {Ω : List (HF.Formula 1)} {R : HF.Formula 6}
    (o : Orders (Joint.augment (baseList Ω)))
    (mp : closedAtInput (Filter.law DecoderLookup.mpTest) ∈ Ω)
    (test : closedAtInput (Filter.law Prepared.Parse.test) ∈ Ω)
    (sm : depth R ≤ 2^252) :
    ∀ u ∈ decoderExtras, Pf (Prepared.localAt (target Ω) R)
      (tr Prepared.location 0 Prepared.checkSlots u) floorHeight := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · rw [closedAtInput,Force.trRename,show Prepared.checkSlots ∘ Fin.elim0 = Fin.elim0
      from funext fun i => i.elim0]
    let Λ := target Ω
    have i := Select.localExtension Λ R
    have v := (Prepared.fiveFields (Γ:=Prepared.localAt Λ R)
      (Prepared.bearingSize sm) (.tail _ List.mem_cons_self)).2.2.1
    exact pad (adjoinAt (Joint.full (Joint.augment (baseList Ω))) i (p:=0) v) (by decide)
  exact seedFacts o mp test sm u hu

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
end
