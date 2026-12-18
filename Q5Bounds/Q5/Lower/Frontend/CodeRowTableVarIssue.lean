import Q5Bounds.Q5.Lower.Frontend.CodeRowSubstBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftBoth
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignVariables
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflStep
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacDispatch

/-! # Issuing an unchanged bound-variable comparison below the current binder -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open Source.Forcing.Arithmetic.Test (tagged)
open Strong (Pf pad carry)
open Row.Unary.Alignment (boundRow scannedVariables scannedBothMap)
open Alignment (stepBound entryTerm entryMap)
variable {n : Nat} {Γ : List (HF.Formula n)} {U T D l M v a i z : Fin n}

theorem Contents.variableIssue (src : Contents Γ U T D l M v) (C : MP.Context Γ U)
    (A : Base Γ) (G : Ground Γ U) (paid : Order.closed n Term.law ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (na : AddSeed.Pf Γ (number a) 0) (tag : Pf Γ (tagged 0 a i) 0)
    (lt : Pf Γ (.mem i z) 0) (h : Fin n) :
    Issue Γ 0 z a a h l M v (2^232+12000) := by
  have num : Pf Γ (number a) 0 := na.enlarge (by decide) le_rfl
  cases src with
  | @one head N data =>
    have fwd := boundRow (head:=head) (U:=U) (T:=T) (D:=D) (N:=N) lt tag
    have n₁ := pad num (show 0 ≤ 512 by decide)
    have both := scannedVariables A G paid terms n₁ n₁ tag tag (by decide) (by decide) fwd
    intro m Δ g e idx u w s y b addr md il
    have t := carry e both
    rw [scannedBothMap] at t
    exact pad ((data.map e).write (form:=false) addr (C.map e) md il t) (by decide)
  | @inst erase insert x p q data =>
    have row := stepBound (insert:=insert) (x:=x) (U:=U) (T:=T) (D:=D) lt num tag
    have out := entryTerm (erase:=erase) (p:=p) (c:=q) row
    intro m Δ g e idx u w s y b addr md il
    have t := carry e out
    rw [entryMap] at t
    exact pad ((data.map e).write (form:=false) addr (C.map e) md il t) (by decide)
  | @subst N V data =>
    have r := Row.Unary.Subst.stepBound (N:=N) (V:=V) (U:=U) (T:=T) (D:=D) lt num tag
    intro m Δ g e idx u w k y b addr md il
    have t := carry e r
    rw [Row.Unary.Subst.compareMap] at t
    exact pad ((data.map e).write (op:=0) (by decide) addr (C.map e) md il t) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
