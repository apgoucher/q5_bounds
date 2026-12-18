import Q5Bounds.Q5.Lower.Frontend.CodeRowTermInductBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagOpen

/-! # The graph of free variables after generalisation -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get)
open DecoderLookup (orderedDepth entryDepth iffF)
open Source.Forcing.Arithmetic.Test (tagged)
open Source.Forcing Source.Forcing.Arithmetic.Test
open private Line.rename_number Line.rename_and Line.rename_comp Line.rename_ex Line.rename_or
  Line.rename_pair Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {i T N a z x U L h τ : Fin n}
def shiftValue (T τ h i x : Fin n) : HF.Formula n :=
  orF (andF (empty i) (.eq x h)) (ex (andF (number 0) (andF (successor 0 i.succ)
    (ex (andF (tagged 1 0 1) (tripleF T.succ.succ 0 τ.succ.succ x.succ.succ))))))

def shiftGraph (T τ h N a : Fin n) : HF.Formula n :=
  .all (.imp (number 0) (.all (.imp (tagged 1 0 1)
    (.all (iffF (entry a.succ.succ.succ 1 0)
      (andF (.mem 2 N.succ.succ.succ)
        (shiftValue T.succ.succ.succ τ.succ.succ.succ h.succ.succ.succ 2 0)))))))

def marked (a : Fin n) := ex (andF (empty 0) (.mem 0 a.succ))

theorem markedDepth (a : Fin n) : depth (marked a) ≤ 8 := of_decide_eq_true rfl

def assignFields (U T τ h N a : Fin n) :=
  andF (.mem a U) (andF (marked a) (shiftGraph T τ h N a))
def assignAt (U T τ h N : Fin n) :=
  ex (assignFields U.succ T.succ τ.succ h.succ N.succ 0)
def assignTest := assignAt (n:=5) 1 2 3 4 0

theorem tagOneSize (a i : Fin n) : depth (tagged 1 a i) ≤ 150 := by
  have h : depth (numeralF (0 : Fin (n+1)) 1) ≤ 100 := by
    rw [numeralF,numeralF]
    exact of_decide_eq_true rfl
  rw [tagged,depth_ex,depth_and,MP.Tag.size]
  omega

private theorem tripleSize (a b c d : Fin n) : depth (tripleF a b c d) = 30 := rfl

theorem shiftTight (T τ h i x : Fin n) : depth (shiftValue T τ h i x) ≤ 165 := by
  have t := tagOneSize (0 : Fin (n+2)) 1
  have si : depth (successor 0 i.succ) = 7 := rfl
  have ei : depth (empty i) = 2 := rfl
  simp only [shiftValue,DecoderLookup.orDepth,depth_and,depth_ex,depth,si,ei,DecoderLookup.numberDepth,
    tripleSize]
  omega

theorem shiftGraphTight (T τ h N a : Fin n) : depth (shiftGraph T τ h N a) ≤ 180 := by
  have t := tagOneSize (0 : Fin (n+2)) 1
  have d := shiftTight T.succ.succ.succ τ.succ.succ.succ h.succ.succ.succ 2 0
  simp only [shiftGraph,DecoderLookup.iffDepth,depth_and,depth,entryDepth,DecoderLookup.numberDepth]
  omega

theorem assignFieldsSize (U T τ h N a : Fin n) : depth (assignFields U T τ h N a) ≤ 195 := by
  have d := shiftGraphTight T τ h N a
  have r := markedDepth a
  simp only [assignFields,depth_and,depth]
  omega

theorem assignSize (U T τ h N : Fin n) : depth (assignAt U T τ h N) ≤ 210 := by
  have d := assignFieldsSize U.succ T.succ τ.succ h.succ N.succ 0
  rw [assignAt,depth_ex]
  omega

theorem assignTestDepth : depth assignTest ≤ 210 := assignSize _ _ _ _ _

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
