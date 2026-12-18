import Q5Bounds.Q5.Lower.Frontend.CodeRecognizeLogicalTheory
import Q5Bounds.Q5.Lower.Frontend.CodeRowLayout

/-! # A single packet for classification, logical decoding and propagation

The logical cases only need the untagged matrices under their own numeral
hypothesis. All tests refer to the same tag, payload, line and formula.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Recognize
open Quantified (ax ap push room)
open Children (D cap answer lift up bindSlots)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

open private added from Q5Bounds.Q5.Lower.Frontend.CodeRecognizeRow

def conclusion := move (Children.answer placement 3 2)

theorem conclusionSize : depth conclusion ≤ 2000 := by
  rw [conclusion,move,depth_rename]
  exact (Children.answerDepth placement 3 2).trans (by decide)

variable {Ξ : List (HF.Formula 5)}

private theorem useAt {tag : HF.Formula 17} {test : HF.Formula 10} {b : Nat}
    (rule : Children.Solves placement 3 2 test b d) (small : b ≤ 2000)
    (a : D (tag :: whereAt Ξ) (move test) e) :
    D (tag :: whereAt Ξ) conclusion (max (d+2) e + 1) := by
  have g := carry (into (opened Ξ) 7 fields) (rule.arrow (frame Ξ) small)
  rw [rename] at g
  exact ap (Quantified.push tag g) a

private theorem useUnary {tag : HF.Formula 17}
    (a : D (tag :: whereAt Ξ) (oneChild site 10 9 8 7) budget) :
    D (tag :: whereAt Ξ) conclusion (budget+3336) := by
  have f : D (tag :: whereAt Ξ) (move shiftCase) (budget+540) := by
    rw [move,shiftCase,moveShift]
    exact (shiftMap site 10 9 8 7).run (added Ξ tag) a
  exact (useAt (Children.shiftRule placement 3 2) (by decide) f).enlarge le_rfl (by decide)

private theorem useMP (a : Inputs Ξ) :
    D (.eq 5 3 :: whereAt Ξ) conclusion (budget+3336) := by
  have f : D (.eq 5 3 :: whereAt Ξ) (move mpCase) (budget+648) := by
    rw [move,mpCase,moveApp]
    exact (appMap site 10 9 8 7).run (added Ξ (.eq 5 3)) a.mp
  exact (useAt (Children.appRule placement 3 2) (by decide) f).enlarge le_rfl (by decide)

private theorem finishPacket (a : Inputs Ξ)
    (logical : D (.mem 5 3 :: whereAt Ξ) conclusion (budget+3336)) :
    D (whereAt Ξ) conclusion (budget+3504) := by
  have t := numbers Ξ
  have large {p : HF.Formula 17} (f : D (whereAt Ξ) p 96) :
      D (whereAt Ξ) p (budget+3336) := f.enlarge le_rfl (by decide)
  exact finiteTag (k:=5) (a:=3) (b:=2) (c:=1) (u:=0) (d:=budget+3336)
    conclusionSize (a.order.enlarge le_rfl (by decide)) (large t.tag) (large t.last)
    (large t.ab) (large t.bc) (large t.cu) ((notLarge a.reject).enlarge le_rfl (by decide))
    logical (useMP a) (useUnary a.generalize) (useUnary a.weaken) (useUnary a.substitute)

end Row.Recognize

namespace Row
open Children (D bindSlots)
open Recognize
open Quantified (ax)

structure Shared (Ξ : List (HF.Formula 5)) : Prop where
  rules : Inputs Ξ
  membership : D (whereAt Ξ) (membershipLaw 17) budget
  prop : ∀ i : Nat, i < 20 →
    D (numeralF 5 i :: whereAt Ξ) (move (Propositional.test Propositional.Layout.canonical i)) budget
  quant : ∀ i : Nat, i < 7 →
    D (numeralF 5 (20+i) :: whereAt Ξ) (move (bindSlots 8 (Quantified.matrix i))) budget

variable {Ξ : List (HF.Formula 5)}

private theorem propRule (w : Propositional.Layout) (i : Nat) (hi : i < 20) :
    Children.Solves placement 3 2 (Propositional.test w i) 887 972 :=
  Children.Solves.bindSlotsAt (b:=851) (d:=396) 12 (Propositional.localTag w i hi) (by decide)

private theorem quantRule (j : Nat) (hj : j < 7) :
    Children.Solves placement 3 2 (bindSlots 8 (Quantified.matrix j)) 974 984 :=
  Children.Solves.bindSlotsAt (b:=950) (d:=600) 8 (Quantified.checkedMatrix j hj) (by decide)

private theorem tagRange {T : Nat → Prop}
    (low : ∀ i, i < 20 → T i) (mid : ∀ j, j < 7 → T (20+j)) (top : T 27)
    (i : Nat) (hi : i < 28) : T i := by
  by_cases a : i < 20
  · exact low i a
  by_cases b : i < 27
  · rw [show i = 20+(i-20) by omega]
    exact mid (i-20) (by omega)
  rw [show i = 27 by omega]
  exact top

private theorem outOfFalse {p : HF.Formula n} (hp : depth p ≤ 2000)
    (bad : D Γ .bot d) : D Γ p (d+10) := by
  apply (Quantified.push (p.imp .bot) bad).impI.classical.enlarge
  · simp only [price,depth,Children.cap]
    omega
  · omega

private theorem Shared.one (a : Shared Ξ) (i : Nat) (hi : i < 28) :
    D (numeralF 5 i :: whereAt Ξ) conclusion (budget+894) := by
  refine tagRange (T:=fun j => D (numeralF 5 j :: whereAt Ξ) conclusion (budget+894)) ?_ ?_ ?_ i hi
  · intro j hj
    exact (useAt (propRule Propositional.Layout.canonical j hj) (by decide) (a.prop j hj)).enlarge
      le_rfl (by decide)
  · intro j hj
    exact (useAt (quantRule j hj) (by decide) (a.quant j hj)).enlarge le_rfl (by decide)
  · exact (outOfFalse conclusionSize (noTheoryTag a.membership)).enlarge le_rfl (by decide)

theorem Shared.logical (a : Shared Ξ) :
    D (.mem 5 3 :: whereAt Ξ) conclusion (budget+3336) := by
  let P := HF.Formula.mem (5 : Fin 17) 3
  have base := Quantified.push P (numbers Ξ).base
  refine belowNumeral (t:=28) (d:=budget+896) (k:=5) (a:=3) (by decide) (by decide) conclusionSize
    ((Quantified.push P a.membership).enlarge le_rfl (by decide))
    (base.enlarge le_rfl (by decide)) ((ax List.mem_cons_self).enlarge le_rfl (Nat.zero_le _)) ?_
  intro i hi
  exact Quantified.push P (Recognize.close ((numeralSize (i:=i) (by omega) (5 : Fin 17)).trans (by decide : 800 ≤ 2000))
    conclusionSize (a.one i hi))

theorem ofShared (a : Shared Ξ) : Deriv (context Ξ) response K H := by
  have fieldSize : depth fields + 3*7 ≤ 2000 :=
    Nat.le_trans (Nat.add_le_add_right fieldsDepth _) (by decide)
  have small := (Children.answerDepth placement 3 2).trans (by decide : 800 ≤ 2000)
  exact ofOpened ((openFields (t:=fields) 7 a.rules.unpack fieldSize small
    (finishPacket a.rules a.logical)).enlarge le_rfl (by decide))

end Row
end Q5Bounds.Frontend.SetProof
end
