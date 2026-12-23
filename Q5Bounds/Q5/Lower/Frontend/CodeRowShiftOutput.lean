import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftSpec
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftTagged
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailProof

/-! # Existence of each value in the reassigned graph

Index zero gets the new head. A positive index reads the term table
at the actual code for the preceding free variable. The graph may be
arbitrarily long, but every application uses the same two tagged-code
and term-totality deductions.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get carry extra)
open MP.Witness.Reach (Base)
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic (Build done)
open private Line.rename_number Line.rename_and Line.rename_comp Line.rename_ex Line.rename_or
  Line.rename_pair Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Q : HF.Formula n}
  {i T N a z x U L h τ : Fin n}

open Rejection.Trail (Fits)
open Rejection.Term (tripleMap)

def output (U T τ h i : Fin n) := ex (andF (.mem 0 U.succ)
  (shiftValue T.succ τ.succ h.succ i.succ 0))

theorem outputSize (U T τ h i : Fin n) : depth (output U T τ h i) ≤ 500 := by
  have hs := shiftTight T.succ τ.succ h.succ i.succ 0
  rw [output,depth_ex,depth_and,depth]
  omega

theorem outputMap (f : Fin n → Fin m) (U T τ h i : Fin n) :
    rename f (output U T τ h i) = output (f U) (f T) (f τ) (f h) (f i) := by
  rw [output,Line.rename_ex,Line.rename_and,rename,shiftValueMap]
  rfl

private theorem supplyValue (x : Fin n) (live : Pf Γ (.mem x U) 8500)
    (v : Pf Γ (shiftValue T τ h i x) 512) : Pf Γ (output U T τ h i) 9000 := by
  have s := outputSize U T τ h i
  refine pad (Deriv.exI (d:=8524) (p:=andF (.mem 0 U.succ) (shiftValue T.succ τ.succ h.succ i.succ 0))
    x ?_ (fit (s.trans (by decide)))) (by decide)
  rw [Line.rename_and,rename,shiftValueMap]
  exact live.andI v (fit (by
    have := shiftTight T τ h i x
    change depth (andF (.mem x U) (shiftValue T τ h i x)) ≤ _
    rw [depth_and,depth]
    omega))

private theorem shiftAtZero (A : Base Γ) (live : Pf Γ (.mem h U) 8192) (z : Pf Γ (empty i) 0) :
    Pf Γ (output U T τ h i) 9000 := by
  refine supplyValue h (pad live (by decide)) ?_
  have a := z.andI (Order.AtRank.refl (by decide) A.eq h) (of_decide_eq_true rfl)
  apply pad _ (show 24+2+13 ≤ 512 by decide)
  exact Fits.left _ (Rejection.Trail.done a) ((shiftTight T τ h i h).trans (by decide))

private theorem shiftAtNext {j : Fin n} (nj : Pf Γ (number j) 0)
    (s : Pf Γ (successor j i) 0) (tag : Pf Γ (tagged 1 a j) 0)
    (v : Pf Γ (tripleF T a τ x) 0) :
    Pf Γ (shiftValue T τ h i x) 512 := by
  have r : Fits Γ (shiftValue T τ h i x) 98 := by
    apply Fits.right (d:=96)
    apply Fits.some (d:=84) j
    rw [Line.rename_and,Line.rename_number,Line.rename_and,Line.rename_ex]
    refine Fits.and (e:=60) (Rejection.Trail.done nj) (Fits.and (e:=36) (Rejection.Trail.done s) ?_)
    apply Fits.some (d:=24) a
    simp only [Line.rename_and,tagged,Line.rename_ex,Line.rename_num,Line.rename_pair,tripleMap]
    exact Fits.and (Rejection.Trail.done tag) (Rejection.Trail.done v)
  exact pad (r ((shiftTight ..).trans (by decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
