import Q5Bounds.Theory.VonNeumannArithmetic

noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Arithmetic
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (three)

def prodF {n} (x y z : Fin n) := SetArithmetic.rename (three x y z) symbols.mul

end Q5Bounds.Frontend.Source.Forcing.Arithmetic
end
