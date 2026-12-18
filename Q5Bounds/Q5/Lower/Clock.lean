import Q5Bounds.Q5.Lower.ClockTester
import Q5Bounds.Q5.Lower.Request
import Q5Bounds.Q5.Lower.ReserveCut
import Q5Bounds.Compiler.Readback

/-!
# From a guarded producer to a standard witness below the table order

The existential is the one delivered by the three-sorted interpretation,
before the final projection that forgets heredity. No computational
bound is placed on testing the bounded arithmetic formula.
-/

namespace Q5Bounds.Q5.Lower.Clock

open LaverWA0 LaverWA0.MoveLive
open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open Q5Bounds.FiniteTable (BinaryFamily)
open NumericalEndpoint (translate standardModel)
open MovePullFunding (Base)
open MoveEntryPort (Rows)

variable {m V L : Nat} {A : BinaryFamily} {s : Base m V}

open private LaverWA0.NumericalEndpoint.standard LaverWA0.NumericalEndpoint.standard_satisfies
  from Q5Bounds.Compiler.Calibration

theorem standardAt (p : Matrix) (n : Nat) :
    (translate p).satisfies (numericalEnv (atNum m n) (empty m)) ↔ witnessed p n := by
  apply (NumericalEndpoint.translate_spec p (numericalEnv (atNum m n) (empty m))).trans
  apply (LaverWA0.NumericalEndpoint.standard_satisfies LaverWA0.NumericalEndpoint.standard p _).trans
  apply Iff.of_eq
  apply congrArg (fun e => p.satisfies e)
  apply Env.ext
  · intro _ v
    cases v with
    | here => rfl
    | there i => cases i
  · intro _ v
    cases v

theorem correct {p : Matrix} {n : Nat} (boundedMatrix : RawEndpoint.Bounded p)
    (yes : ¬ Negative (read (translate p) (atNum m n) (empty m))) : witnessed p n := by
  apply (standardAt (m := m) p n).mp
  exact Classical.byContradiction fun no =>
    yes ((negative_read (MoveDynamicNumericalExit.translatedArithmetic p boundedMatrix.arithmetic)).mpr no)

theorem witness {p : Matrix} {C : Base m V → Prop} (boundedMatrix : RawEndpoint.Bounded p)
    (wide : 12 ≤ V) (rank : formulaRank (translate p) + 1 ≤ V)
    (money : Reserve A (cutCost L 18) s) (supply : C s)
    (preserve : ∀ {u t : Base m V} {fs}, C u → Rows A fs u t V → C t)
    (body : Producer A m V L C (translate p)) :
    ∃ n, n < m ∧ witnessed p n := by
  obtain ⟨n,small,yes⟩ := bounded wide rank money supply preserve body
  exact ⟨n,small,correct boundedMatrix yes⟩

end Q5Bounds.Q5.Lower.Clock
