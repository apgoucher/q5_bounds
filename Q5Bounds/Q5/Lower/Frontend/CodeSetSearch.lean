import Q5Bounds.Q5.Lower.Frontend.CodeSetPacket

/-! # Witnesses and absoluteness for a forced numerical search

The witness principle accepts an arbitrary set formula with three
slots. Only the second principle requires a numerical matrix. Neither
principle mentions the verifier book, a proof code or the root answer.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open CodeInduction.ForcedFinish
open Source.Forcing (Decoder)
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename three)
open private LaverWA0.SetArithmetic.noSlots from Q5Bounds.Theory.Arithmetic

variable {n : Nat}

def matrix (P : MatrixEval.P) : HF.Formula 3 :=
  SetArithmetic.formula ArithmeticPath.canonical
    LaverWA0.SetArithmetic.noSlots.bind.bind.bind
    (MatrixEval.Limited.compile MatrixEval.Limited.top MatrixEval.registers P)

def someNat (p : HF.Formula (n+1)) : HF.Formula n := ex (andF (number 0) p)

def bothNat (p : HF.Formula (n+2)) : HF.Formula n := someNat (someNat p)

def pointwise (p q : HF.Formula (n+2)) : HF.Formula n :=
  .all (.imp (number 0) (.all (.imp (number 0) (.imp p q))))

/-- Slots m,n,C,R,N,z. There is a valid condition forcing u on the
check names of the three ground values m,n,z. The four new slots are
the condition followed by the names in matrix order. -/
def checked (u : HF.Formula 3) : HF.Formula 6 :=
  ex (ex (ex (ex (andF (.mem 0 6) <|
    andF (rename (three 1 4 4) GraphKit.Checks.formula) <|
    andF (rename (three 2 5 5) GraphKit.Checks.formula) <|
    andF (rename (three 3 9 9) GraphKit.Checks.formula) <|
    andF (.mem 1 8) <| andF (.mem 2 8) <| andF (.mem 3 8)
      (rename (Fin.cases 0 (Fin.cases 6 (Fin.cases 7 (Fin.cases 8 (three 1 2 3)))))
        (Restricted.test atomic u))))))

/-- Slots p,C,R,N,y,z. The check-name test pins y to the input z. -/
def extractBody (u : HF.Formula 3) : HF.Formula 6 :=
  .imp (rename (three 1 2 3) Link.orderF) <|
  .imp (.mem 0 1) <| .imp (.mem 4 3) <|
  .imp (rename (three 4 5 5) GraphKit.Checks.formula) <|
  .imp (number 5) <|
  .imp (rename (Atomic.five 0 1 2 3 4) (Restricted.test atomic (bothNat u)))
    (rename (Decoder.four 1 2 3 5) (bothNat (checked u)))

def extractF (u : HF.Formula 3) : HF.Formula 1 :=
  .all (.all (.all (.all (.all (extractBody u)))))

/-- Slots C,R,N,z. The matrix implication is used at two arbitrary
ground numbers, with no existential assertion in its conclusion. -/
def reflectBody (u : HF.Formula 3) : HF.Formula 4 :=
  .imp (rename (three 0 1 2) Link.orderF) <| .imp (number 3) <|
    pointwise (checked u) (rename (three 0 1 5) u)

def reflectF (P : MatrixEval.P) : HF.Formula 1 :=
  .all (.all (.all (reflectBody (matrix P))))

end Q5Bounds.Frontend.SetProof.Search
end
