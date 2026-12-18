import Q5Bounds.Q5.Lower.Frontend.CodeArithmeticNext
import Q5Bounds.Q5.Lower.Frontend.CodeArithmeticClose
import Q5Bounds.Q5.Lower.Frontend.CodeArithmeticAddRow
import Q5Bounds.Q5.Lower.Frontend.CodeArithmeticMulRow

/-! # Agreement for the two kinds of arithmetic graph

The predecessor and its successor occupy slots 1 and 0 respectively.
Use the two row witnesses only after verifying the predecessor belongs
to the given iteration length. The product comparison can then use
the previously established uniqueness of addition.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Iteration
open LaverWA0 VonNeumannArithmetic
open AddSeed
open Next (up scope carry)

theorem addNext : AddNext := by
  intro n Γ g h y E fg fh l r
  obtain ⟨m,prev⟩ := Next.read (y:=y) (g:=g) (h:=h) E
  have a := addRead (g:=up g) (carry l) m
  have b := addRead (g:=up h) (carry r) m
  exact Next.close (y:=y) (g:=g) (h:=h)
    (addRow (j:=0) (Next.retained E) (carry fg) (carry fh)
      (get (.tail _ (.tail _ List.mem_cons_self))) prev a b)

theorem mulNext : MulNext := by
  intro n Γ g h y x add E fg fh l r
  obtain ⟨m,prev⟩ := Next.read (y:=y) (g:=g) (h:=h) E
  have a := mulRead (g:=up g) (x:=up x) (carry l) m
  have b := mulRead (g:=up h) (x:=up x) (carry r) m
  have unique : Order.closed (n+2) GroundMatrix.Terms.Addition.uniqueF ∈ scope Γ y g h :=
    .tail _ (.tail _ (.tail _ (Opening.freshLaw (Opening.freshLaw add))))
  exact Next.close (y:=y) (g:=g) (h:=h)
    (mulRow (j:=0) unique (Next.retained E) (carry fg) (carry fh)
      (get (.tail _ (.tail _ List.mem_cons_self))) prev a b)

/-- The two ground inductions now have all of their graph laws. -/
theorem groundCalibration : Calibration :=
  (arithmeticSteps addNext mulNext).calibration

end Q5Bounds.Frontend.SetProof.Iteration
end
