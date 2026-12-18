import Q5Bounds.Q5.Lower.Frontend.CodeUnionRename

/-! # All three Collection instances in the verifier background -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical.Local.Vacant (closedAtSetup)
open Atoms.Equation (cell row block atV atU atS closeFour closeFive Instances)
open Force (K)

namespace RawCollect

private def innerP := cell (n:=5) ⟨3,4,4⟩ 2 1
private def middleP := Atoms.Equation.row (n:=7) ⟨5,6,6⟩ 4 3 1 0
private def outerP := Atoms.Equation.block (n:=6) ⟨4,5,5⟩ 3 1 0

private theorem innerEq : atV = sentenceAt 0 innerP := by
  rw [sentenceAt,innerP,insertBound]; rfl
private theorem middleEq : atU = sentenceAt 0 middleP := by
  rw [sentenceAt,middleP,rowBound]; rfl
private theorem outerEq : atS = sentenceAt 0 outerP := by
  rw [sentenceAt,outerP,blockBound]; rfl

theorem innerAtSetup : Deduction start (Line.read (closeFive atV) Fin.elim0) K 16313 := by
  rw [innerEq]
  exact closedAtSetup (atFive (P:=innerP) ((Atoms.Equation.cellDepth ..).trans (by decide)))

theorem middleAtSetup : Deduction start (Line.read (closeFive atU) Fin.elim0) K 16313 := by
  rw [middleEq]
  exact closedAtSetup (atFive (P:=middleP) ((Atoms.Equation.rowDepth ..).trans (by decide)))

theorem outerAtSetup : Deduction start (Line.read (closeFour atS) Fin.elim0) K 16311 := by
  rw [outerEq]
  exact closedAtSetup (atFour (P:=outerP) ((Atoms.Equation.blockDepth ..).trans (by decide)))

end RawCollect

def withCollection (Ω : List (HF.Formula 1)) :=
  closedAtInput (closeFive atV) :: closedAtInput (closeFive atU) ::
  closedAtInput (closeFour atS) :: Ω

variable {Ω : List (HF.Formula 1)}

theorem Background.withCollection (h : Background Ω) : Background (SetProof.withCollection Ω) := by
  have s := h.consClosed RawCollect.outerAtSetup le_rfl (by decide)
  have u := s.consClosed RawCollect.middleAtSetup le_rfl (by decide)
  exact u.consClosed RawCollect.innerAtSetup le_rfl (by decide)

theorem collectionInputs (Ω : List (HF.Formula 1)) : Instances (withCollection Ω) :=
  ⟨.head _,.tail _ (.head _),.tail _ (.tail _ (.head _))⟩

theorem collectionKept {p : HF.Formula 1} (h : p ∈ Ω) : p ∈ withCollection Ω :=
  .tail _ (.tail _ (.tail _ h))

end Q5Bounds.Frontend.SetProof
end
