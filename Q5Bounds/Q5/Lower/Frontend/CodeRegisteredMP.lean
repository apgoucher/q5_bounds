import Q5Bounds.Q5.Lower.Frontend.CodeJointRegistration

/-! # A registered induction test for the modus ponens row

The predicate keeps distributivity, guarded associativity and history
agreement together. This module pays for the test, leaving the
progress argument to the proof row.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderLookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open Source.Forcing.Arithmetic (prodF)

def mpDist : HF.Formula 1 :=
  let body : HF.Formula 7 :=
    .imp (plus 5 4 3) (.imp (prodF 5 6 2)
      (.imp (prodF 4 6 1) (.imp (prodF 3 6 0) (plus 2 1 0))))
  .all (.all (.all (.all (.all (.all body)))))

def mpAssoc : HF.Formula 1 :=
  let body : HF.Formula 6 :=
    .imp (prodF 4 3 2) (.imp (prodF 3 5 1)
      (.imp (prodF 2 5 0) (prodF 4 1 0)))
  .all (.imp (rename (fun _ => 0) mpDist)
    (.all (.all (.all (.all body)))))

def mpTest : HF.Formula 5 :=
  andF (andF (rename (fun _ => 0) mpAssoc) (rename (fun _ => 0) mpDist))
    (andF (number 0) agreementTest)

open GraphKit (depth depth_and depth_rename)
open Search.Reflection.Operation.Forward.Joint

theorem mpDepth : depth mpTest = 145 := by
  have a : depth mpAssoc = 141 := by decide
  have b : depth mpDist = 139 := by decide
  have c : depth agreementTest = 32 := by decide
  simp only [mpTest,depth_and,depth_rename,a,b,c,numberDepth]
  decide

theorem mpSmall : ∀ u ∈ [mpTest], depth u ≤ 210 := by
  intro u hu
  obtain rfl := List.mem_singleton.mp hu
  exact mpDepth.le.trans (by decide)

theorem mpClosed : depth (RawSeparate.sepF mpTest) = 161 := by
  rw [lawDepth,mpDepth]

theorem mpFilter : depth (Filter.body mpTest) ≤ 687 := by
  unfold Filter.body
  apply (Filter.testDepth ..).trans
  rw [mpDepth]

theorem mpRows :
    Lookup.rows [mpTest] = RawSeparate.sepF mpTest :: Mono.laws := rfl

end Q5Bounds.Frontend.SetProof.DecoderLookup
end
