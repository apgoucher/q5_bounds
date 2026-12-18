import Q5Bounds.Q5.Lower.Frontend.CodeSetEqRegular
import Q5Bounds.Q5.Lower.Frontend.CodeSetMem
import Q5Bounds.Q5.Lower.Frontend.CodeSetBaseLift

/-! # The four atomic rules from the preorder and the equality equation -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms
open LaverWA0
open Force (Pf pad)
variable {Ω : List (HF.Formula 1)}

theorem ofEquation (o : Force.Preorder (context Ω) site) (h : EqLaw Ω) : Atoms Ω where
  refl := pad (o.refl 0) (by decide)
  trans := pad (o.trans 0 1 2) (by decide)
  downEq := pad (eqDown o h) (by decide)
  downMem := pad (downMemOfOrder o) (by decide)
  regularEq := pad (eqRegular o h (memberLaw o)) (by decide)
  regularMem := pad (regularMemOfOrder o) (by decide)

theorem ofFixedEquation (r : Pf (context Ω) reflexivity (2^238))
    (t : Pf (context Ω) transitivity (2^238)) (h : EqLaw Ω) : Atoms Ω :=
  ofEquation (Force.order r t) h

end Q5Bounds.Frontend.SetProof.Atoms
end
