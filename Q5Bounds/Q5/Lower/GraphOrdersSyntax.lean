import Q5Bounds.Choice.StageRecursion
import Q5Bounds.Choice.TermTest
import Q5Bounds.Q5.Lower.GraphOrdersRegular

/-! # Fixed formulas for the term orders

The recursion used in the order construction is unchanged. We give
its level tests the fixed syntax of the graph hierarchy. This gives
one finite list of transfers for all regular source stages. -/
noncomputable section
namespace Q5Bounds.Q5.Lower.GraphKit.Orders
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (two rename)
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Term
open Q5Bounds.Choice.SetForcing.Certificate

variable {n : Nat}

def inLevelF (x θ : Fin n) : HF.Formula n :=
  ex (andF (rename (two 0 θ.succ) levelFormula) (.mem x.succ 0))

def regularF (σ : Fin n) := rename (fun _ => σ) regular
def coordinateF (σ : Fin n) := rename (fun _ => σ) (andF regular (.imp limitStage .bot))

def rawF : HF.Formula 1 :=
  let typed : HF.Formula 6 := andF (rowF 4 3 2 1 0) (andF (coordinateF 3)
    (andF (.mem 2 3) (andF (inLevelF 1 3) (inLevelF 0 3))))
  let rank : HF.Formula 4 := .imp (.mem 0 3) (.imp (inLevelF 0 2) (inLevelF 0 1))
  let index : HF.Formula 6 := .imp (hasF 5 4 2 1 0) (.mem 2 3)
  andF (.all (.imp (.mem 0 1) (ex (ex (ex (ex typed)))))) (andF
    (.all (.imp (regularF 0) (ex (andF (.mem 0 1) (.all rank)))))
    (.all (.imp (coordinateF 0) (ex (andF (.mem 0 1) (.all (.all (.all index))))))))

def cutF (p σ d : Fin n) : HF.Formula n :=
  let a : HF.Formula (n+1) := .mem 0 d.succ
  let b := andF (.mem 0 p.succ) (inLevelF 0 σ.succ)
  .all (andF (.imp a b) (.imp b a))

def stepF (g σ p q : Fin n) : HF.Formula n :=
  let old := ex (andF (cutF p.succ.succ.succ (Fin.succ (Fin.succ 0)) 0)
    (tripleF g.succ.succ.succ (Fin.succ (Fin.succ 0)) (Fin.succ 0) 0))
  andF (inLevelF p σ) <| andF (inLevelF q σ) <| andF (rename (fun _ => p) rawF)
    (.all (.imp (.mem 0 σ.succ) (.imp (coordinateF 0) (.all
      (.imp old (consistentF g.succ.succ p.succ.succ q.succ.succ 1 0))))))

def relationF (σ p q : Fin n) := StageTest.template stepF σ p q

def edgeF : HF.Formula 2 :=
  ex (ex (andF (ordered 1 0 2) (andF (relationF 3 1 0) (relationF 3 0 0))))

def carrierF : HF.Formula 2 := relationF 1 0 0

def setF (φ : HF.Formula 2) : HF.Formula 2 :=
  let q := rename (two (0 : Fin 3) 2) φ
  .all (andF (.imp (.mem 0 1) q) (.imp q (.mem 0 1)))

def tests := functionTests (setF carrierF) ++ functionTests (setF edgeF) ++
  [ambientTest (cutF 0 1 2 : HF.Formula 3), ambientTest (entry 0 1 2 : HF.Formula 3)] ++ gapsTests

end Q5Bounds.Q5.Lower.GraphKit.Orders
