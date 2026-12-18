import Q5Bounds.Q5.Lower.Frontend.GenericZFDCDepth
import Q5Bounds.Q5.Lower.Frontend.GenericZFDCLocal
import Q5Bounds.Q5.Lower.Frontend.GenericZFDCPush

/-! # Cost of the first failure formula and graph moves -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice (solution seqFormula dcFormula)
open Q5Bounds.Q5.Lower GraphKit
open SetArithmetic (three)
open private Q5Bounds.Frontend.Source.Forcing.Realize.Critical.sets
  from Q5Bounds.Q5.Lower.Frontend.GenericZFDCDepth
private theorem container_bound (E F : HF.Formula 2) (C : HF.Formula 3)
    (b : depth E ≤ 430) (c : depth F ≤ 430) (d : depth C ≤ 430) (P : HF.Formula 9) (a : depth P ≤ 566) :
    depth (ex <| ex <|
      andF (SetArithmetic.rename (SetArithmetic.two 0 3) E) <|
      andF (SetArithmetic.rename (SetArithmetic.two 1 3) F) <|
      ex <| ex <| ex <| ex <| ex <|
      andF (.mem 3 7) <| andF (.mem 4 7) <| andF (.mem 2 8) <| andF (.mem 0 5) <|
      andF (SetArithmetic.rename (three 1 2 2) C) P : HF.Formula 2) ≤ 620 := by
  simp only [depth,depth_and,depth_ex,depth_rename]
  omega

theorem containerDepth : depth container ≤ 620 := by
  have h := forceDepth failure (0 : Fin 9) 5 6 (three 3 4 1)
  have f : depth failure ≤ 120 := by
    simp only [failure,depth,depth_and,depth_ex,depth_rename]
    decide +kernel
  have u : ∀ (a b : Nat), a ≤ 86 + 4 * b → b ≤ 120 → a ≤ 566 := by omega
  obtain ⟨e,d⟩ := Q5Bounds.Frontend.Source.Forcing.Realize.Critical.sets
  exact container_bound _ _ _ e d Checks.small _ (u _ _ h f)

theorem forceCost {n} (φ : HF.Formula n) (small : depth φ ≤ 120) (arity : n ≤ 3) :
    (forceTest φ).size ≤ 4700 := by
  refine (ambientTest_bound _).trans ?_
  have h := forceDepth φ (0 : Fin (n+3)) 1 2 Atomic.slots
  omega

private theorem six (A B C D E F : Test) (a : A.size ≤ 4700) (b : B.size ≤ 4700)
    (c : C.size ≤ 4700) (d : D.size ≤ 4700) (e : E.size ≤ 4700) (f : F.size ≤ 4700) :
    size [A,B,C,D,E,F] ≤ 4750 := by
  simp only [size]
  omega

theorem moveCost : size moveTests ≤ 4750 := by
  have a := forceCost (.eq 0 1 : HF.Formula 2) (by decide) (by decide)
  have b := forceCost (.imp (.eq 0 1) .bot : HF.Formula 2) (by decide) (by decide)
  have c := forceCost (.mem 0 1 : HF.Formula 2) (by decide) (by decide)
  have d := forceCost (entry 0 1 2 : HF.Formula 3) (by decide +kernel) (by decide)
  have e := forceCost (seqFormula 0 1 2 : HF.Formula 3) (by decide +kernel) (by decide)
  have f := forceCost (.imp solution .bot) (by decide +kernel) (by decide)
  exact six _ _ _ _ _ _ a b c d e f

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical
