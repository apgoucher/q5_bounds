import Q5Bounds.Q5.Lower.Frontend.CodeSetupArithmetic
import Q5Bounds.Q5.Lower.Frontend.CodeArithmeticFirst

/-! # Comparing the two iteration records

Use the number test on the second argument and open the two graph records
independently. In the combined context their graphs are in slots 5 and 2.
The two empty keys are in slots 4 and 1 and the initial values in 3 and 0.
Only the two final entries are compared. Both record eliminations cost
144 above the local comparison, and the final introductions cost 20.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Iteration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open GroundMatrix.Terms
open GroundMatrix.Terms.Addition (cap)
open AddSeed
open Search.Reflection.NumberLaws.Pure (Basis)
open MulAdvance (scope up carry liftSlot witness openThree)

def AddNext : Prop := ∀ {n : Nat} {Γ : List (HF.Formula n)} {g h y : Fin n},
  Basis Γ → Pf Γ (functional g) 120 → Pf Γ (functional h) 120 →
  Pf Γ (AddAdvance.steps g y) 120 → Pf Γ (AddAdvance.steps h y) 120 →
  Pf Γ (advance y g h) 8000

def MulNext : Prop := ∀ {n : Nat} {Γ : List (HF.Formula n)} {g h y x : Fin n},
  Order.closed n Addition.uniqueF ∈ Γ →
  Basis Γ → Pf Γ (functional g) 120 → Pf Γ (functional h) 120 →
  Pf Γ (MulAdvance.steps g x y) 120 → Pf Γ (MulAdvance.steps h x y) 120 →
  Pf Γ (advance y g h) 8000

end Q5Bounds.Frontend.SetProof.Iteration
end
