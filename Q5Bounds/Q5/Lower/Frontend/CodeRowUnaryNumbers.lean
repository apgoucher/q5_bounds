import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderHeader
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportGuard

/-! # Reading the weakening and substitution tags on actual unary proof rows -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open Strong (Pf get pad extra ap)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem tagAt30 : Pf (Unary.initial 1) (numeralF 5 30) (2^224) := by
  have w := Recognize.numbers (rowOf registered)
  have j := Recognize.nextNumeral (by decide) w.base w.ab
  have k := Recognize.nextNumeral (k:=29) (by decide) j (w.bc.enlarge le_rfl (by decide))
  have m := Input.membership (Unary.data 1).1.eq
  have e : Pf (Unary.initial 1) (.eq 5 1) 168 := get (.tail _ List.mem_cons_self)
  exact pad (Recognize.moveNumber (i:=30) (by decide) (pad m (by decide)) e
    (extra _ (extra _ k))) (by decide)

theorem tagAt31 : Pf (Unary.initial 0) (numeralF 5 31) (2^224) := by
  have w := (Recognize.numbers (rowOf registered)).bound
  have e : Pf (Unary.initial 0) (.eq 5 0) 0 := get (.tail _ List.mem_cons_self)
  have E := (Unary.data 0).1.eq
  have a : Order.AtRank.Agree Strong.K (Unary.initial 0)
      (fun _ : Fin 1 => 0) (fun _ => 5) 5 :=
    fun _ => ⟨Order.AtRank.symm (by decide) E e,pad e (by decide)⟩
  have b := Probe.literalSize (0 : Fin 1)
  have q := Order.AtRank.congr E (numeralF 0 31) (by unfold Strong.K;omega)
    _ _ a (by decide)
  rw [Line.rename_num,Line.rename_num] at q
  exact pad (ap q (extra _ (extra _ w))) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection
end
