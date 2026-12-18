import Q5Bounds.Q5.Lower.GraphStages

noncomputable section
namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (two three rename)
open Q5Bounds.Theory (ordinalFormula)

namespace Orders

def boundF : HF.Formula 3 :=
  ex (andF (.mem 0 3) (.all (.all (.imp (.mem 1 4)
    (.imp (.mem 0 5) (.imp (entry 3 1 0) (.mem 0 2)))))))

def badF : HF.Formula 3 := andF (functional 0) (.imp boundF .bot)
def valueF : HF.Formula 3 := ex (andF (.mem 0 3) (entry 1 2 0))

/-- Use the specified syntax of the hierarchy, so this test is independent
of the particular ambient model and of choices of defining formulas. -/
def regular : HF.Formula 1 :=
  let test : HF.Formula 3 := .all (.imp (functional 0) (rename (three 0 1 3) boundF))
  andF (ordinalFormula 0) <| andF (ex (.mem 0 1)) <|
    andF (.all (.imp (.mem 0 1) (ex (andF (.mem 1 0) (.mem 0 2)))))
      (.all (.imp (.mem 0 1) (ex (andF (rename (two 0 1) levelFormula) test))))

def above : HF.Formula 2 :=
  ex (andF (.mem 1 0) (andF (.mem 0 2) (rename (fun _ => 0) regular)))

def limitStage : HF.Formula 1 :=
  andF regular (.all (.imp (.mem 0 1) above))

def both : HF.Formula 1 := andF stage limitStage

def regularTests : List Test :=
  [failureTest (.imp badF .bot), ambientTest badF, ambientTest valueF,
    ambientTest (entry 0 1 2 : HF.Formula 3), ambientTest above]

def gapsTests := gapTests both ++ regularTests ++ stageTests

end Orders
end Q5Bounds.Q5.Lower.GraphKit
end
