import Q5Bounds.Q5.Lower.Frontend.CodeDecoderCommutativePair
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderExchangeClosed

/-! # Closed derivations for the arithmetic laws

All arithmetic inputs are supplied from the initial context.
The two commutativity implications need no separate number premises
since their graph antecedents already assert them. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s c : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open Unpair (before plusMap plusNumber left right splitAt)

open Unpair (prodMap sumZero advanceSum)
open Unpair.LeftProof (Compare AddInd)
open Values (rel renRel relMap)

open Source (Deduction)
open CodeInduction.ForcedFinish
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

theorem Facts.mulAt (F : Facts Γ) (p : Pf Γ (prodF x y z) 48) :
    Pf Γ (prodF y x z) (2^220) := by
  have m : Pf Γ (MulAdvance.product x y z) 48 := p
  have r : price (MulAdvance.product x y z) ≤ K := by rw [price,MulAdvance.productDepth];decide
  have a := (m.right r).left
    (by simp only [price,depth_and,AddAdvance.numDepth,MulAdvance.runDepth]; decide)
  exact mul F.data F.compare F.left F.addInd F.ind (pad (m.left r) (by decide))
    (pad a (by decide)) p

theorem Facts.addAt (F : Facts Γ) (p : Pf Γ (plus x y z) 48) :
    Pf Γ (plus y x z) (2^220) := by
  have g := Difference.guards p
  exact add F.data F.compare F.left F.addInd F.ind g.1 g.2 p

theorem pairDepth (x y z : Fin n) : depth (pairF x y z) = 141 := by
  change depth (.imp (.imp (Unpair.lower x y z) .bot) (Unpair.upper x y z)) = 141
  simp only [depth,Unpair.lowerDepth,Unpair.upperDepth]
  rfl

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
end
