import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicUse
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicEvaluate
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSlots
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicDistribution

/-! # Scanner deductions for propositional logic and distribution

The scanner supplies a parse at the actual line address. Rewire that
tree to the fixed circuit and existentially close its auxiliary addresses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval (P E)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf get extra carry pad ap)
open Trail (Fits Stage)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open Item1SchemaChallenge (sig)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e i j : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
    {s : Stage B m} {f : Fin m → Fin n} {U k : Fin n}
    {p q : HF.Formula n}

open Children (bindSlots)
open Propositional (Layout atCode schema circuit)
open GraphKit (depth_ex)

private theorem slotsDepth (j : Nat) (p : HF.Formula (n+j)) :
    depth (bindSlots (n:=n) j p) = depth p + 3*j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [bindSlots,ih,depth_ex]
    omega

theorem checkedCircuit (scan : Shared) (ps : List (HF.Formula 5)) {i : Nat} (hi : i < 20) :
    Pf (numeralF 5 i :: tableOf (laws ps)) (Recognize.move (circuit Layout.canonical i))
      (Recognize.budget-1356) := by
  have hj : i < 27 := by omega
  have sm : depth (circuit Layout.canonical i) ≤ 2000 := by
    rw [circuit,slotsDepth]
    have low : Propositional.Small (atCode Layout.canonical i) := fun _ => Children.answerDepth ..
    have bound := Propositional.eqnSize low (schema i)
    have ht : (schema i).height ≤ 4 := (Propositional.checked ⟨i,hi⟩).1
    omega
  refine pad (fromPattern scan sm hj (Tagged.finish sm (schemaSmall ⟨i,hj⟩) ?_)) (by decide)
  intro n Γ f e paid test tag X Y Z W h
  rw [← Propositional.schema_code hi] at h
  obtain ⟨ρ,he,w⟩ := wire hi h
  obtain ⟨σ,hs,ht⟩ := reslot hi f ρ he
  have num := MP.numMap e rootNum
  rw [← he] at num
  have z := evaluate (D:=f (Recognize.site 3)) hi (lookupBase.map e) (decoderGround.map e)
    (carry e liveAssignment) num w
  rw [← ht] at z
  have k := Propositional.introCircuit Layout.canonical i hi σ z
  rw [hs] at k
  exact pad k (by decide)

theorem matrixDepth {i : Nat} (hi : i < 7) :
    depth (bindSlots 8 (Quantified.matrix i)) ≤ 2000 := by
  rw [slotsDepth]
  have := (Quantified.checkedMatrix i hi).bound
  omega

theorem checkedTagged (scan : Shared) {ps : List (HF.Formula 5)} {i : Nat} (hi : i < 7)
    (b : Tagged ps (bindSlots 8 (Quantified.matrix i)) (20+i) (Pattern.logical (20+i))) :
    Pf (numeralF 5 (20+i) :: tableOf (laws ps))
      (Recognize.move (bindSlots 8 (Quantified.matrix i))) Recognize.budget := by
  have hj : 20+i < 27 := by omega
  have sm := matrixDepth hi
  exact pad (fromPattern scan sm hj (Tagged.finish sm (schemaSmall ⟨20+i,hj⟩) b)) (by decide)

theorem checkedDistribution (scan : Shared) (ps : List (HF.Formula 5)) :
    Pf (numeralF 5 (20+1) :: tableOf (laws ps))
      (Recognize.move (bindSlots 8 (Quantified.matrix 1))) Recognize.budget := by
  refine checkedTagged scan (i:=1) (by decide) ?_
  intro n Γ f e paid test tag X Y Z W h
  exact distribution (f:=f) h (lookupBase.map e) (decoderGround.map e)
    (carry e liveAssignment) (MP.numMap e rootNum)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
