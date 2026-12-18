import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryRegisters
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderTags

/-! # Constant comparisons in the unary scanner -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MP.Witness.Reach (Base)
open Trail (Fits Stage)
open Calc (Tree)
open AddSeed (Pf pad)

variable {n : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k u c d v x y a r q : Fin n}

theorem tagLiteral (A : Base Γ) (w : Nat) (hw : w ≤ 31) (nk : Pf Γ (number k) 0)
    (tag : Strong.Pf Γ (numeralF k w) 0) :
    Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r)
      (.eq (.var 7) (.lit w))) (2^230) := by
  let f := slots L Z X l D M i h k u c d v x y a r
  have outer : Flag.Register stage f 7 k :=
    ⟨.there (.there (.there (.there (.there (.there (.there (.there .here))))))),rfl,rfl⟩
  have t : Tree Γ stage.slots f stage.reg (.lit w) k 0 :=
    .lit (pad nk (by decide)) hw tag.arithmetic
  exact Tree.checkVar (t:=stage) (j:=7) A outer (pad nk (by decide)) t (by decide)

theorem zeroLiteral (A : Base Γ) (nv : Pf Γ (number v) 0)
    (z : Strong.Pf Γ (numeralF v 0) 0) :
    Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r)
      (.eq (.var 12) (.lit 0))) (2^230) := by
  let f := slots L Z X l D M i h k u c d v x y a r
  have inner : Flag.Register stage f 12 v :=
    ⟨.there (.there (.there (.there .here))),rfl,rfl⟩
  have t : Tree Γ stage.slots f stage.reg (.lit 0) v 0 :=
    .lit (pad nv (by decide)) (by decide) z.arithmetic
  exact Tree.checkVar (t:=stage) (j:=12) A inner (pad nv (by decide)) t (by decide)
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
end
