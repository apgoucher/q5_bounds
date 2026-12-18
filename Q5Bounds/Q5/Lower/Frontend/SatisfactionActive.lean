import Q5Bounds.Q5.Lower.Frontend.SatisfactionParser
import Q5Bounds.Q5.Lower.Frontend.SatisfactionReach
import Q5Bounds.Q5.Lower.Frontend.SatisfactionReplay

noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test
open LaverWA0 VonNeumannArithmetic
open Definable (pairAt)

def replay : Replay where
  language := decoder
  line := andF (number 1) (andF (number 2)
    (ex (ex (andF (entry 2 1 0) (andF (.imp (number 1) .bot) (andF (.mem 5 1)
     (andF (pairAt Definable.reach 0 3) (pairAt Definable.head 3 4))))))))
  axiomNode := Definable.leaf.compile (fun _ => 1)

end Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test
end
