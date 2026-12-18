import Q5Bounds.Q5.Lower.GraphHierarchyZF

namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename two)

namespace Premise

def atIndex {n : Nat} (P : HF.Formula 1) (i : Fin n) : HF.Formula n := rename (fun _ => i) P
def aboveOmega : HF.Formula 1 := ex (andF (.mem 0 1) (.all (andF (.imp (.mem 0 1) (number 0)) (.imp (number 0) (.mem 0 1)))))
def downward : HF.Formula 1 := .all (.all (.imp (entry 2 1 0) (.all (.imp (.mem 0 2) (ex (entry 4 1 0))))))
def stages (P : HF.Formula 1) : HF.Formula 8 :=
  andF (atIndex P 1) <| andF (atIndex P 2) <| andF (atIndex P 3) <|
    andF (atIndex P 4) <| andF (atIndex P 5) (atIndex P 6)
def chain : HF.Formula 8 :=
  andF (.mem 1 2) <| andF (.mem 2 3) <| andF (.mem 3 4) <|
    andF (.mem 4 5) (.mem 5 6)
def arrows : HF.Formula 8 := andF (entry 0 1 3) <| andF (entry 0 2 5) (entry 0 4 6)
def fixed : HF.Formula 8 :=
  andF (rename (two 7 1) levelFormula) (.all (.imp (.mem 0 8) (entry 1 0 0)))
def data (P laws : HF.Formula 1) : HF.Formula 8 :=
  andF (stages P) <| andF chain <| andF arrows <| andF fixed <|
    andF (atIndex aboveOmega 1) <| andF (functional 0) <|
    andF (atIndex downward 0) (atIndex laws 0)
def sentence (P laws : HF.Formula 1) : HF.Formula 0 :=
  ex (ex (ex (ex (ex (ex (ex (ex (data P laws))))))))

end Premise
end Q5Bounds.Q5.Lower.GraphKit
