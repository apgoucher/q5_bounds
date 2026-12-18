import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonCapacity
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagPremise

/-! # Replay a parsed one-hole header as an arithmetic expression

The parser supplied all numeral and pairing facts at hypotheses.
Their height-zero derivations are just assumptions under context maps.
This lets the replay use the arithmetic fragment's smaller rank bound.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (testTerms testFormulas one row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small initial start done)
open Row.Rejection.Probe.Calc (Tree)
open Strong (Pf pad carry ap get)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {X x r y w L l c M Z a i h b T D U v s j B : Fin n}

namespace Root
open MatrixEval.RejectPath (Pattern)
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Row.Rejection.Probe
open SetArithmetic (Slots)

theorem initialFact {q : HF.Formula n} {k : Nat} (a : Pf Γ q 0) : AddSeed.Pf Γ q k :=
  a.arithmetic

def levels : Pattern → Nat
  | .node l r => max (levels l) (levels r) + 1
  | _ => 0

def unary : Pattern → Bool
  | .lit k => decide (k ≤ 31)
  | .x => true
  | .node l r => unary l && unary r
  | _ => false

def variableBody (p : Pattern) :=
  p.read (E.var 10) (.lit 0) (.lit 0) (.lit 0)

theorem formulaTest : unary (shell .x) = true ∧ levels (shell .x) = 47 := by
  decide +kernel

variable {B₀ : SortContext sig} {t : Stage B₀ m}
  {f : Fin m → Fin n} {p : Pattern} {k : Nat}

theorem replay (reg : Row.Rejection.Flag.Register t f 10 b)
    (na : Pf Γ (number a) 0)
    (read : Logic.Read Γ b b b b p a) (use : unary p = true) (w : levels p ≤ k) :
    Tree Γ t.slots f t.reg (variableBody p) a k := by
  induction read generalizing k with
  | x => exact .reg reg (initialFact na)
  | y | z | w => simp [unary] at use
  | lit num =>
    rw [unary,decide_eq_true_eq] at use
    exact .lit (initialFact na) use (initialFact num)
  | pair nx ny pr _ _ ih jh =>
    rw [unary,Bool.and_eq_true] at use
    rw [levels] at w
    cases k with
    | zero => omega
    | succ k =>
      exact .node (initialFact na) (initialFact pr) (ih nx use.1 (by omega))
        (jh ny use.2 (by omega))

theorem formTree (reg : Row.Rejection.Flag.Register t f 10 b)
    (na : Pf Γ (number a) 0) (read : Logic.Read Γ b b b b (shell .x) a) :
    Tree Γ t.slots f t.reg (variableBody (shell .x)) a 47 :=
  replay reg na read formulaTest.1 formulaTest.2.le

end Root

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
