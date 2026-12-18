import Q5Bounds.Q5.Lower.Frontend.CodeAddSeedMul
import Q5Bounds.Q5.Lower.Frontend.CodeArithmeticAgreement
import Q5Bounds.Q5.Lower.Frontend.CodePatch
import Q5Bounds.Q5.Lower.Frontend.CodeMulAdvance
import Q5Bounds.Q5.Lower.Frontend.CodeTermMul

/-! # Arithmetic inputs after constructing the initial graphs and successor steps -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open CodeInduction.ForcedFinish
open GroundMatrix.Terms
open GroundMatrix.Terms.Addition (Fact cap)

namespace Iteration

/-- Both comparisons use this same Separation instance. -/
def assumptions := NumberSetup.seed :: RawSeparate.sepF P :: AddSeed.theory

theorem supply : Supply start Fin.elim0 assumptions cap (2^224) := by
  refine ⟨fun i => i.elim0, ?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact NumberSetup.seedSmall
  rcases List.mem_cons.mp hp with rfl | hp
  · exact separation.enlarge le_rfl (by decide)
  exact (AddSeed.supply.facts p hp).enlarge le_rfl (by decide)

/-- The product graph iterates addition, so its step is allowed to use
    the already proved uniqueness of sums. -/
theorem compareBoth {d e : Nat}
    (add : Deriv assumptions Addition.uniqueF cap d)
    (mul : Deriv (Addition.uniqueF :: assumptions) Multiplication.uniqueF cap e)
    (room : 2^224 + d + e ≤ cap) :
    Fact start Addition.uniqueF cap ∧ Fact start Multiplication.uniqueF cap := by
  have a := add.transport le_rfl supply
  have next : Supply start Fin.elim0 (Addition.uniqueF :: assumptions) cap (2^224+d) := by
    refine ⟨fun i => i.elim0, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact a
    exact (supply.facts p hp).enlarge le_rfl (Nat.le_add_right ..)
  exact ⟨a.enlarge le_rfl ((Nat.le_add_right _ e).trans room),
    (mul.transport le_rfl next).enlarge le_rfl room⟩

end Iteration

/-- The single-key update uses Separation and membership induction.
The proof does not assume the output graph is already available. -/
theorem additionStep : Fact start Addition.advanceF 18434 :=
  Patch.priced Patch.separation

/-- Both initial graphs and both successor steps have been constructed. -/
structure ArithmeticSteps : Prop where
  addUnique : Fact start Addition.uniqueF cap
  mulUnique : Fact start Multiplication.uniqueF cap

theorem ArithmeticSteps.ofPure {d e : Nat}
    (add : Deriv Iteration.assumptions Addition.uniqueF cap d)
    (mul : Deriv (Addition.uniqueF :: Iteration.assumptions) Multiplication.uniqueF cap e)
    (room : 2^224 + d + e ≤ cap) : ArithmeticSteps := by
  obtain ⟨a,b⟩ := Iteration.compareBoth add mul room
  exact ⟨a,b⟩

theorem ArithmeticSteps.calibration (h : ArithmeticSteps) : Calibration :=
  Multiplication.calibration ⟨AddSeed.seed,additionStep.enlarge le_rfl (by decide),h.addUnique⟩
    ⟨AddSeed.mulSeed,MulAdvance.advance,h.mulUnique⟩

end Q5Bounds.Frontend.SetProof
end
