import Q5Bounds.Q5.Lower.Frontend.CodeLinkData
import Q5Bounds.Q5.Lower.Frontend.CodeForceLeafOrder

/-! # Reading the order and input from the eleven verifier fields -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
variable {V : Type} {m : V → V → Prop}

/-- These are the tuples used by the two differently sized forcing tests. -/
def rowFields (f : Fin 11 → V) : Fin 12 → V :=
  Fin.cases (f 0) (Fin.cases (f 1) (Fin.cases (f 2)
    (Fin.cases (f 3) (Fin.cases (f 8) (fun i => f i.succ.succ.succ.succ)))))

def fixedFields (f : Fin 11 → V) : Fin 9 → V := fun j => f ⟨j.val,by omega⟩
end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
