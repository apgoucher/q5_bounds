import Q5Bounds.Q5.Lower.Frontend.GenericZFDCInstall
import Q5Bounds.Q5.Lower.Frontend.GenericZFDCReflection
import Q5Bounds.Q5.Lower.Frontend.GenericZFDCScript
import Q5Bounds.Q5.Lower.UniformReply
import Q5Bounds.Q5.Lower.Verification

/-! # The bounded positive branch in the strengthened graph scope

A deduction in the opened graph and input context gives a priced script
directly. The arithmetic verifier, tests and installation are fixed.
-/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive

abbrev context := Uniform.General.context requests (Uniform.table MatrixEval.reject)
abbrev conclusion := Uniform.accepted (Uniform.table MatrixEval.check)

variable {k L : Nat}

theorem boundedScript (small : k + 5 ≤ L) (room : 5960 ≤ L)
    (valid : Deduction context conclusion k k) :
    ∃ D : Script (MatrixEval.verifier MatrixEval.reject),
      RawKernel.cost D ≤ Lower.Replay.localLimit L - 6 := by
  have depth : Uniform.testDepth MatrixEval.reject + 5 ≤ L :=
    (Nat.add_le_add_right MatrixEval.reject_depth.le 5).trans
      (le_trans (by decide : 42 + 5 ≤ 5960) room)
  exact Uniform.General.compile valid small
    (le_trans (by decide : 33 ≤ 5960) room) depth (setupCost.trans room)

set_option exponentiation.threshold 512 in
theorem positive (h : ∃ d, 32 ≤ period d 1) (small : k + 5 ≤ allowance)
    (valid : Deduction context conclusion k k) :
    WitnessBound ZFCsuperhuge (q5 h) symbolLimit := by
  have rise := allowance_le_limit
  have room : 5960 ≤ allowance := by decide
  obtain ⟨D,paid⟩ := boundedScript (small.trans rise) (room.trans rise) valid
  intro p hp
  exact Fixed.bound h le_rfl
    ⟨MoveDynamicNumericalExit.translatedArithmetic _ (MatrixEval.shape MatrixEval.reject).arithmetic,
      MatrixEval.answers MatrixEval.reject_safe⟩ (install _) D paid hp

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical
