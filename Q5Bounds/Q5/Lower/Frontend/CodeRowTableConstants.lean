import Q5Bounds.Q5.Lower.Frontend.CodeRowSubstBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftProp
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflProp
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacDispatch

/-! # Constant comparisons in the common table interface

The constant tag excludes the two implication rows removed in the
vacuity construction. The same comparison can therefore be written
in every kind of table, independently of the current binder depth.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf pad carry)
open Row.Unary.Alignment (scannedConstant scannedMap)
open Alignment (entryMap stepConstant)
variable {n : Nat} {Γ : List (HF.Formula n)} {U T D l M v a i h : Fin n}

theorem Contents.constant (src : Contents Γ U T D l M v) (C : MP.Context Γ U)
    (A : Base Γ) (G : Ground Γ U) (flag : Bool)
    (na : AddSeed.Pf Γ (number a) 0) (nh : AddSeed.Pf Γ (number h) 0)
    (ni : AddSeed.Pf Γ (number i) 0)
    (lab : AddSeed.Pf Γ (numeralF h (if flag then 1 else 0)) 0)
    (outer : AddSeed.Pf Γ (pairF h i a) 0) (zero : AddSeed.Pf Γ (numeralF i 0) 0)
    (z tag : Fin n) :
    Issue Γ 1 z a a tag l M v (2^232+12000) := by
  have lift : AddSeed.K ≤ Strong.K := by decide
  have n₁ : Pf Γ (number a) 512 := na.enlarge lift (by decide)
  have n₂ : Pf Γ (number h) 512 := nh.enlarge lift (by decide)
  have n₃ : Pf Γ (number i) 512 := ni.enlarge lift (by decide)
  have v₁ := lab.enlarge lift le_rfl
  have v₂ := outer.enlarge lift le_rfl
  have v₃ := zero.enlarge lift le_rfl
  cases src with
  | @one head N data =>
    have r := scannedConstant (head:=head) (N:=N) (T:=T) (D:=D) (z:=z)
      flag A G n₁ n₂ n₃ v₁ v₂ v₃
    intro m Δ g e idx u w s y b addr md il
    have t := carry e r
    rw [scannedMap] at t
    exact pad ((data.map e).write (form:=true) addr (C.map e) md il t) (by decide)
  | @inst erase insert x p q data =>
    have r := stepConstant (insert:=insert) (x:=x) (T:=T) (D:=D) (z:=z)
      flag A G n₁ n₂ n₃ v₁ v₂ v₃
    have s := data.noTag C (k:=if flag then 1 else 0) (by split <;> decide)
      (by split <;> decide) v₁ v₂ r
    intro m Δ g e idx u w k y b addr md il
    have t := carry e s
    rw [entryMap] at t
    exact pad ((data.map e).write (form:=true) addr (C.map e) md il t) (by decide)
  | @subst N V data =>
    have r := Row.Unary.Subst.stepConstant (N:=N) (V:=V) (T:=T) (D:=D) (z:=z)
      flag A G n₁ n₂ n₃ v₁ v₂ v₃
    intro m Δ g e idx u w k y b addr md il
    have t := carry e r
    rw [Row.Unary.Subst.compareMap] at t
    exact pad ((data.map e).write (op:=1) (by decide) addr (C.map e) md il t) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
