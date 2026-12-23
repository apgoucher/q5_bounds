import Q5Bounds.Q5.Lower.GraphHierarchyZF
import Q5Bounds.Q5.Lower.Two.Pair
import Q5Bounds.Q5.Lower.Frontend.GenericZFDCGaps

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
/-- Extra stages needed by the two earlier master conditions. The
three fresh slots are the image Y, its preimage z, and the first image
λ of κ. The old slots, shifted by 3, retain E,κ,u,τ,a,v,b,L.
No relation between Y and u is needed. -/
noncomputable def bridgeBody : HF.Formula 11 :=
  let P := Q5Bounds.Frontend.Source.Forcing.Realize.dcStage
  andF (andF (atIndex P 2) (andF (atIndex P 1) (atIndex P 0))) <|
    andF (andF (.mem 4 1) (andF (.mem 1 2) (andF (.mem 2 0)
      (andF (.mem 0 6) (.mem 2 5))))) <|
        andF (entry 3 4 2) (andF (entry 3 2 6) (entry 3 1 0))

noncomputable def bridge : HF.Formula 8 := ex (ex (ex bridgeBody))

noncomputable def arrows : HF.Formula 8 :=
  andF (andF (twoStep 0 1 3) bridge) (andF (entry 0 2 5) (entry 0 4 6))
def fixed : HF.Formula 8 :=
  andF (rename (two 7 1) levelFormula) (.all (.imp (.mem 0 8) (entry 1 0 0)))
noncomputable def data (P laws : HF.Formula 1) : HF.Formula 8 :=
  andF (stages P) <| andF chain <| andF arrows <| andF fixed <|
    andF (atIndex aboveOmega 1) <| andF (functional 0) <|
    andF (atIndex downward 0) (atIndex laws 0)
noncomputable def sentence (P laws : HF.Formula 1) : HF.Formula 0 :=
  ex (ex (ex (ex (ex (ex (ex (ex (data P laws))))))))

end Premise
end Q5Bounds.Q5.Lower.GraphKit
