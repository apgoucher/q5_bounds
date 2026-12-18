import Q5Bounds.Q5.Lower.Frontend.CodeDecoderLeft

/-! # Separation for addition with a successor in the first position

The parameter x is fixed. The induction predicate quantifies over
all its successors to keep just one free parameter in the scheme. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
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
    {x y z w a b i j t u v r s : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open private Unpair.twoOpen Unpair.underTwo from Q5Bounds.Q5.Lower.Frontend.CodeDecoderNext
open GroundMatrix.Terms

def addRows (x b i y c : Fin n) :=
  andF (plus x i y) (andF (successor y c) (plus b i c))

def addPair (x b i : Fin n) := ex (ex (addRows x.succ.succ b.succ.succ i.succ.succ 1 0))

def addPoint (x i : Fin n) :=
  HF.Formula.all (.imp (successor x.succ 0) (addPair x.succ 0 i.succ))

abbrev AddInd (Γ : List (HF.Formula n)) :=
  Order.closed n (Values.sep (addPoint 1 0)) ∈ Γ

theorem addPairSize (x b i : Fin n) : depth (addPair x b i) ≤ 200 := by
  simp only [addPair,depth_ex,addRows,depth_and,Unpair.plusDepth,AddAdvance.succDepth]
  decide

theorem addSmall : depth (addPoint (1 : Fin 2) 0) ≤ 1000 := by
  have q := addPairSize (1 : Fin 2).succ 0 (0 : Fin 2).succ
  rw [addPoint,depth,depth,AddAdvance.succDepth]
  omega

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
end
