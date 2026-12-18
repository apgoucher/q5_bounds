import Q5Bounds.Q5.Lower.Frontend.GenericZFDCProof
import Q5Bounds.Q5.Lower.Frontend.RealizeTests
import Q5Bounds.Q5.Lower.GraphSentence

/-! # Requests and closed graph premise -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical
open LaverWA0
open Q5Bounds.Q5.Lower.GraphKit

def requests : List Test := requirements ++ Clause.tests tests.clauses

def graph : HF.Formula 0 := Premise.sentence dcStage (Clause.laws tests.clauses)

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical
