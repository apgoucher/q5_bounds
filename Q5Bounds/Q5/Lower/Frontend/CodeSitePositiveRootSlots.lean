import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailDepth
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveInput
import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonDeny

/-! # Registers for the outer-root test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf pad get carry extra fit)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small)
open Row.Rejection.Trail (start)
open Row.Rejection.Probe.Calc (Tree)
open MatrixEval (P E)
open MatrixEval.RejectRoot (badRoot)
open MatrixEval.Coding (pair)
open MatrixEval.RejectPath
variable {n d : Nat} {Γ : List (HF.Formula n)}
    {X w L i m h u b x r : Fin n}

def stage := ((((Row.Rejection.Trail.initial.push 7).push 8).push 9).push 6).push 10

def slots (X w L i m h u b : Fin n) : Fin 8 → Fin n :=
  Fin.cases b (Fin.cases u (Fin.cases h (Fin.cases m (Fin.cases i (three L w X)))))

def test := P.both (.neg (.eq (.var 7) (.lit 2)))
  (Pattern.select (MatrixEval.RejectRoot.root ArithmeticPath.canonical) 11)
def proofCode := P.eq (.var 1) (pair (pair (E.var 7) (.var 8)) (pair (E.var 9) (.var 6)))
def bodyCode := P.eq (.var 10) (pair (E.var 8) (.var 9))

def final := P.both proofCode (.both bodyCode (.neg test))

open private Line.ScreenDepth.plainCost from Q5Bounds.Q5.Lower.Frontend.CodeScreenedDepth

theorem testDepth (ρ : Fin 8 → Fin n) : depth (stage.view ρ test) ≤ 2^245 := by
  have a := Line.ScreenDepth.plainCost
  change Line.ScreenDepth.cost (P.either (.ex 7 (.ex 8 (.ex 9 (.ex 6 (.ex 10 final)))))
    (report unannotated)) ≤ 80000000 at a
  rw [Line.ScreenDepth.cost,Line.ScreenDepth.cost,Line.ScreenDepth.cost,Line.ScreenDepth.cost,
    Line.ScreenDepth.cost,Line.ScreenDepth.cost,final,Line.ScreenDepth.cost,Line.ScreenDepth.cost,
    Line.ScreenDepth.cost] at a
  have p : Row.Rejection.Trail.Prepared stage :=
    ((((Row.Rejection.Trail.Prepared.start.push 7).push 8).push 9).push 6).push 10
  apply (p.bound ρ test).trans
  omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
