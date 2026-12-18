import Q5Bounds.Embeddings.Certificate
import Q5Bounds.Q5.Lower.GraphHierarchyZF
import Q5Bounds.Q5.Lower.GraphWitness

namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.DoughertyJech.Embeddings.Relations (certificateFormula)
open Q5Bounds.Theory (ordinalFormula)
open SetArithmetic (two three rename)

def between : HF.Formula 2 := ex (andF (.mem 1 0) (.mem 0 2))

def stageCase : HF.Formula 2 :=
  -- The five witnesses place W, U, y, e and β ahead of γ and κ.
  let witness : HF.Formula 7 :=
    andF (ordinalFormula 4) <| andF (rename (two 1 5) levelFormula) <|
    andF (rename (two 0 4) levelFormula) <|
    andF (rename (three 1 0 3) certificateFormula) <|
    andF (entry 3 6 2) <| andF (.mem 5 2) (.all (.imp (.mem 0 7) (entry 4 0 0)))
  .imp (ordinalFormula 0) (.imp (.mem 1 0) (ex (ex (ex (ex (ex witness))))))

def stage : HF.Formula 1 :=
  andF (ordinalFormula 0) (andF (.all (.imp (.mem 0 1) between)) (.all stageCase))

def initialTests : List Test :=
  ambientTest between :: witnessTests (.imp stageCase .bot)

theorem initialTests_bound : size initialTests ≤ 8 * depth stageCase + 200 := by
  unfold initialTests
  generalize stageCase = C
  have a := ambientTest_bound between
  have d : depth between ≤ 7 := by decide
  have b := witness_cost (.imp C .bot)
  rw [depth,depth] at b
  rw [size]
  omega

end Q5Bounds.Q5.Lower.GraphKit
