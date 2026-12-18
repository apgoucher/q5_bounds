import Q5Bounds.Q5.Lower.Frontend.CodeJointArithmetic

/-! # Exposing the arithmetic report separately from the row dispatch

An unrecognized tag has to supply a specific arithmetic report.
The rest of the enclosing search is supplied by the row compiler. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open LaverWA0

open Source.Forcing.Arithmetic.Test (numeralF)
open Children (D bindSlots)
open Recognize (whereAt overflow budget site twoChildren oneChild move)

abbrev rowOf (Ψ : List (HF.Formula 0)) := Ψ.map (Order.closed 5)

theorem reportUnder {Ψ} (a : TagReport Ψ) :
    D (whereAt (rowOf Ψ)) overflow budget :=
  reject (fun _ i => List.mem_map_of_mem i) a

theorem oldTable : rowOf arithmeticLaws = DecoderArithmetic.Commutative.rowTheory 5 := rfl

theorem fromReport (a : TagReport arithmeticLaws) :
    D (whereAt (DecoderArithmetic.Commutative.rowTheory 5)) overflow budget := by
  rw [← oldTable]
  exact reportUnder a

abbrev table := whereAt (DecoderArithmetic.Commutative.rowTheory 5)

abbrev tableOf (Ψ : List (HF.Formula 0)) := whereAt (rowOf Ψ)

structure TestsFor (Ψ : List (HF.Formula 0)) : Prop where
  report : TagReport Ψ
  mp : D (.eq 5 3 :: tableOf Ψ) (twoChildren site 10 9 7) budget
  generalize : D (.eq 5 2 :: tableOf Ψ) (oneChild site 10 9 8 7) budget
  weaken : D (.eq 5 1 :: tableOf Ψ) (oneChild site 10 9 8 7) budget
  substitute : D (.eq 5 0 :: tableOf Ψ) (oneChild site 10 9 8 7) budget
  prop : ∀ i : Nat, i < 20 → D (numeralF 5 i :: tableOf Ψ)
    (move (Propositional.test Propositional.Layout.canonical i)) budget
  quant : ∀ i : Nat, i < 7 → D (numeralF 5 (20+i) :: tableOf Ψ)
    (move (bindSlots 8 (Quantified.matrix i))) budget

theorem TestsFor.remaining {Ψ} (t : TestsFor Ψ) : Input.Remaining (rowOf Ψ) :=
  ⟨reportUnder t.report,t.mp,t.generalize,t.weaken,t.substitute,t.prop,t.quant⟩

abbrev Tests := TestsFor arithmeticLaws

theorem Tests.row (t : Tests) : Input.Remaining (DecoderArithmetic.Commutative.rowTheory 5) := by
  rw [← oldTable]
  exact t.remaining

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
