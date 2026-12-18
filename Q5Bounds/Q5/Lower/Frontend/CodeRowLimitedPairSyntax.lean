import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedPairOp

/-! # The two arithmetic branches of the bounded pair test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf get ap pad extra)
open Values (carry room fit)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex)
open MP.Witness.Reach.Pure (openTwo)
open private Line.rename_ex Line.rename_and Line.rename_prod Line.rename_plus
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.prodDepth Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y z a b c i j t u v k l : Fin n}

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MatrixEval.Limited (operation)
open SetArithmetic (Slots)
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
variable {B : SortContext sig}
local notation "Sym" => ArithmeticPath.canonical
local notation "add" => MatrixEval.Limited.plus
local notation "mul" => MatrixEval.Limited.times

private theorem sqGraph (s : Slots B [] n) (x : Fin n) (i : Variable B N) :
    SetArithmetic.graph Sym s x (mul (.bvar i) (.bvar i)) = sq (s.bound i) x := by
  rw [MatrixEval.Limited.times,SetArithmetic.graph,varGraph,varGraph]
  rfl

private theorem incGraph (s : Slots B [] n) (x : Fin n) (i j : Variable B N) :
    SetArithmetic.graph Sym s x (add (mul (.bvar i) (.bvar i)) (.bvar j)) =
      incSq (s.bound i) (s.bound j) x := by
  rw [MatrixEval.Limited.plus,SetArithmetic.graph,sqGraph,varGraph]
  rfl

private theorem twiceGraph (s : Slots B [] n) (x : Fin n) (i j : Variable B N) :
    SetArithmetic.graph Sym s x (add (add (mul (.bvar i) (.bvar i)) (.bvar i)) (.bvar j)) =
      incTwice (s.bound i) (s.bound j) x := by
  rw [MatrixEval.Limited.plus,SetArithmetic.graph,incGraph,varGraph]
  rfl

theorem operationPair (s : Slots B [] n) (i j k : Variable B N) :
    SetArithmetic.formula Sym s
      (operation (.bvar i) (.bvar j) (.bvar k) .pair) =
    pairOp (s.bound i) (s.bound j) (s.bound k) := by
  rw [operation,SetArithmetic.formula,SetArithmetic.formula,SetArithmetic.formula,less,
    SetArithmetic.formula,SetArithmetic.formula,SetArithmetic.formula,less,
    incGraph,twiceGraph,varGraph]
  rfl

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
