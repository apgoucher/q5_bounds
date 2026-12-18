import Q5Bounds.Q5.Lower.Frontend.ForcingGraphMove
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphMoveLaw

/-! # Registration of the eleven transports on the collected graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit
open SetArithmetic (rename)
open Force (K Pf get pad)
open Prepared (telescope telescopeDepth shiftSlots openBlock closeBlock)

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing Source.Forcing.Realize
open Stored (D)

theorem onTuple {n : Nat} {P : HF.Formula n} (hc : Clause.move P ∈ tests.clauses) :
    D opened (atGraph .here (Clause.move P).law) allowance := by
  have arity : n ≤ 6 := (tests.cost _ hc).2.trans (by decide)
  have hp : depth P ≤ 470 := (fits.clauses _ hc).1
  exact (moveLaw P arity (hp.trans (by decide))
    (Stored.movement P arity (hp.trans (by decide)) (Critical.inNames hc))).enlarge le_rfl (by decide)

private def reflectAtOne : Clause → Bool
  | .move _ => true
  | @Clause.reflect n _ => n == 1

theorem reflectArity {n : Nat} {P : HF.Formula (n+1)}
    (hc : Clause.reflect P ∈ tests.clauses) : n = 1 := by
  have check : tests.clauses.all reflectAtOne = true := by decide +kernel
  exact eq_of_beq (List.all_eq_true.mp check _ hc)

def Reflection : Prop := ∀ {P : HF.Formula 2}, Clause.reflect P ∈ tests.clauses →
  D opened (atGraph .here (Clause.reflect P).law) allowance

theorem registerOfReflection (r : Reflection) : Registered := by
  intro c hc
  cases c with
  | move P => exact onTuple hc
  | @reflect n P =>
    obtain rfl := reflectArity hc
    exact r hc

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble
end
