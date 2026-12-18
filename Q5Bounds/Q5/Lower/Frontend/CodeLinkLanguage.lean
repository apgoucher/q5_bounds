import Q5Bounds.Q5.Lower.Frontend.CodeForceRead
import Q5Bounds.Q5.Lower.Frontend.CodeLinkDataAt

/-! # A one-input ground formula for the eleven verifier fields -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (Holds rename holds_rename two three)
open Line.Ground (inductionF invariantF readout premise)

def combine {α : Type} (pair : α → α → α)
    (a b i j s ind out refl trans data check : α) : α :=
  pair a (pair b (pair i (pair j (pair s (pair
    (pair ind (pair out (pair refl (pair trans data)))) check)))))

/-- The original number occupies slot 11. The other slots are the
eleven fields, with the root repeated in the current-line position. -/
def testsF : HF.Formula 12 :=
  combine andF
    (rename (two 0 1) (.mem 0 1))
    (rename (three 2 0 0) (entry 0 1 2))
    (rename (two 8 3) (.mem 0 1))
    (rename (two 9 3) (.mem 0 1))
    (rename (two 10 3) (.mem 0 1))
    (rename (fixedFields Fin.castSucc) (Restricted.test atomic (inductionF (invariantF Line.acceptable))))
    (rename (rowFields Fin.castSucc) (Restricted.test atomic readout))
    (rename (two 1 2) Line.Ground.reflF)
    (rename (two 1 2) Leaf.transF)
    dataF
    (rename (rowFields Fin.castSucc) (Restricted.test atomic (premise Line.acceptable)))

def requestF : HF.Formula 1 :=
  ex (ex (ex (ex (ex (ex (ex (ex (ex (ex (ex testsF))))))))))

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
