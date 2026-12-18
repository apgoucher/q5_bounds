import Q5Bounds.Q5.Lower.Frontend.GenericZFDCAssemble
import Q5Bounds.Q5.Lower.Frontend.SourceReplay
import Q5Bounds.Q5.Lower.Frontend.TestRank

/-! # A bounded positive deduction produces a raw kernel proof

Both tests are kept symbolic when estimating the cost of the script.
The proof of the graph setup is charged separately.
-/
namespace Q5Bounds.Frontend.Uniform.General
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open NumericalEndpoint (translate)
open Source (Deduction)

variable {ts : List GraphKit.Test} {bad : MatrixEval.P} {k L : Nat}

theorem compile (valid : Deduction (context ts (table bad))
    (accepted (table MatrixEval.check)) k k) (small : k + 5 ≤ L)
    (room : 33 ≤ L) (depth : testDepth bad + 5 ≤ L)
    (fit : GraphKit.size (GraphKit.standard ts) ≤ L) :
    ∃ d : Fixed.Proof (Fixed.setup ts) (translate (MatrixEval.verifier bad)),
      RawKernel.cost d ≤ Replay.localLimit L - 6 := by
  obtain ⟨d,r,h⟩ := valid
  let body := assemble ts (table bad) (table MatrixEval.check) d
  have rank : body.rank ≤ L :=
    (rank_assemble ts (table bad) (table MatrixEval.check) d).trans
      (max_le (r.trans ((Nat.le_add_right _ _).trans small)) (test_bound_at room depth))
  have height : body.height ≤ L := by
    rw [show body.height = _ from height_assemble ts (table bad) (table MatrixEval.check) d]
    omega
  exact ⟨script body,script_cost body (by omega) fit rank height⟩

end Q5Bounds.Frontend.Uniform.General
