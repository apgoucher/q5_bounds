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

theorem sqMake (E : AddSeed.Env Γ) (h : Pf Γ (prodF x x t) 24) :
    Build Γ (sq x t) AddSeed.K 96 := by
  apply Build.two (d:=72) x x
  rw [Line.rename_and,Line.rename_and,Line.rename_prod]
  exact (done (E.refl x)).and ((done (E.refl x)).and (done h))

theorem incMake (E : AddSeed.Env Γ) (h : Pf Γ (prodF x x t) 24)
    (l : Pf Γ (plus t y z) 48) : Build Γ (incSq x y z) AddSeed.K 144 := by
  apply Build.two (d:=120) t y
  rw [Line.rename_and,sqMap,Line.rename_and,Line.rename_plus]
  exact (sqMake E h).and ((done (E.refl y)).and (done l))

theorem twiceMake (E : AddSeed.Env Γ) (h : Pf Γ (prodF x x t) 24)
    (l : Pf Γ (plus t x u) 48) (k : Pf Γ (plus u y z) 48) :
    Build Γ (incTwice x y z) AddSeed.K 192 := by
  apply Build.two (d:=168) u y
  rw [Line.rename_and,incSqMap,Line.rename_and,Line.rename_plus]
  exact (incMake E h l).and ((done (E.refl y)).and (done k))

theorem lhsMake (E : AddSeed.Env Γ) (h : Pf Γ (prodF y y t) 24)
    (l : Pf Γ (plus t x z) 48) : Build Γ (lhs x y z) AddSeed.K 180 := by
  apply Build.one (d:=168) z
  rw [Line.rename_and,incSqMap]
  exact (incMake E h l).and (done (E.refl z))

theorem rhsMake (E : AddSeed.Env Γ) (h : Pf Γ (prodF x x t) 24)
    (l : Pf Γ (plus t x u) 48) (k : Pf Γ (plus u y z) 48) :
    Build Γ (rhsPair x y z) AddSeed.K 228 := by
  apply Build.one (d:=216) z
  rw [Line.rename_and,twiceMap]
  exact (twiceMake E h l k).and (done (E.refl z))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
