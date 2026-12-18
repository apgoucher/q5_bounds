import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonCapacity
import Q5Bounds.Q5.Lower.RootMatch

/-! # Arithmetic expression sizes in the two positive scans

A register and a literal have height zero, as in Calc.Tree. Count every
binary operation in the bounded comparison, including the operations
inside the address and the test of the selected residue.
-/
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.ScanSize
open Q5Bounds.Q5.Lower
open LaverWA0
open GraphKit (depth)
open MatrixEval (E P bvar op)
open MatrixEval.Coding (pair)
open MatrixEval.RejectRoot.Numeric (rules missing mismatch)
open private MatrixEval.RejectRoot.Numeric.Emit.pure MatrixEval.RejectRoot.Numeric.Emit.shift
  MatrixEval.RejectRoot.Numeric.Emit.low MatrixEval.RejectRoot.Numeric.Emit.arr
  MatrixEval.RejectRoot.Numeric.Emit.eq MatrixEval.RejectRoot.Numeric.Emit.mem
  MatrixEval.RejectRoot.Numeric.Emit.all
  from Q5Bounds.Q5.Lower.RootMatch

def height : E → Nat
  | .var _ | .lit _ => 0
  | .bin _ a b => max (height a) (height b) + 1

def literal : E → Nat
  | .var _ => 0
  | .lit j => j
  | .bin _ a b => max (literal a) (literal b)

/-- The maximum of a cost over all arithmetic operands in p. -/
def largest (cost : E → Nat) : P → Nat
  | .eq x y | .lt x y => max (cost x) (cost y)
  | .imp a b | .both a b | .either a b | .iff a b => max (largest cost a) (largest cost b)
  | .all _ a | .ex _ a | .neg a => largest cost a

private theorem node (x y : E) : height (pair x y) = max (height x) (height y)+1 := rfl

theorem pureBound {n a} (p : HF.Formula n) (σ : Fin n → E) (h : ∀ i, height (σ i) ≤ a) :
    height (MatrixEval.RejectRoot.Numeric.Emit.pure σ p) ≤ a + 2 * depth p + 4 := by
  induction p generalizing a with
  | bot =>
    change 1 ≤ a+2*0+4
    omega
  | eq i j =>
    have l := h i
    have r := h j
    simp only [MatrixEval.RejectRoot.Numeric.Emit.pure, MatrixEval.RejectRoot.Numeric.Emit.eq, op, bvar, node, depth]
    change max 0 (max (max 0 (height (σ i))+1) (max 0 (height (σ j))+1)+1)+1 ≤ _
    omega
  | mem i j =>
    have l := h i
    have r := h j
    simp only [MatrixEval.RejectRoot.Numeric.Emit.pure, MatrixEval.RejectRoot.Numeric.Emit.mem, bvar, node, depth]
    change max 0 (max (max 0 (height (σ i))+1) (max (max 0 (height (σ j))+1) 0+1)+1)+1 ≤ _
    omega
  | imp p q ih jh =>
    have l := ih σ h
    have r := jh σ h
    rw [MatrixEval.RejectRoot.Numeric.Emit.pure,MatrixEval.RejectRoot.Numeric.Emit.arr,op,node,node,depth]
    change max 0 (max (height (MatrixEval.RejectRoot.Numeric.Emit.pure σ p)) (height (MatrixEval.RejectRoot.Numeric.Emit.pure σ q))+1)+1 ≤ _
    omega
  | @all k p ih =>
    have shifted : ∀ i : Fin (k+1), height (MatrixEval.RejectRoot.Numeric.Emit.shift σ i) ≤ a+1 := by
      refine Fin.cases (Nat.zero_le _) ?_
      intro i
      change max (height (σ i)) 0 + 1 ≤ _
      have := h i
      omega
    have b := ih (MatrixEval.RejectRoot.Numeric.Emit.shift σ) shifted
    rw [MatrixEval.RejectRoot.Numeric.Emit.pure,MatrixEval.RejectRoot.Numeric.Emit.all,node,depth]
    change max 0 (height (MatrixEval.RejectRoot.Numeric.Emit.pure (MatrixEval.RejectRoot.Numeric.Emit.shift σ) p))+1 ≤ _
    omega

local notation "S" => ArithmeticPath.canonical

/-- Exact maxima in the actual bounded scans, with the quotient
multiplication, successor and address operations included. -/
theorem grammar :
    largest height rules = 25 ∧ largest height missing = 25 ∧
    largest literal missing = 10 ∧ largest weight missing = 1056 := by decide +kernel

theorem emission :
    largest height (MatrixEval.RejectRoot.Numeric.Emit.check S) = 276 ∧
    largest height (mismatch S) = 276 ∧ largest literal (mismatch S) = 10 ∧
    largest weight (mismatch S) = 10315 := by decide +kernel

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (Arg)
open MatrixEval.Limited (bound)
open SetArithmetic (Slots)
open Row.Rejection.Probe
open Calc (Tree)

variable {B : SortContext sig} {n m j k : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x : Fin n} {a : E}

/-- A certificate at a larger height can always be used at the computed
height of its syntax tree, or at any intermediate height. -/
theorem resize (g : Tree Γ s f ρ a x k) (h : height a ≤ j) : Tree Γ s f ρ a x j := by
  induction g generalizing j with
  | reg r num => exact .reg r num
  | lit num small eq => exact .lit num small eq
  | binary num eq _ _ l r =>
    rw [height] at h
    cases j with
    | zero => omega
    | succ j => exact .binary num eq (l (by omega)) (r (by omega))

theorem treeWeight (g : Tree Γ s f ρ a x k) : weight a ≤ 168+38*k := by
  induction g with
  | reg => rw [weight]; omega
  | lit _ h _ => rw [weight]; omega
  | binary _ _ _ _ l r => rw [weight]; omega

/-- Even the full 320-level allowance fits a 16384-level ceiling.
The same estimate applies under each operand binder. -/
theorem ceiling (g : Tree Γ s f ρ a x k) (hk : k ≤ 320) :
    depth (Calc.ceiling s f (bound ρ a)) ≤ 12328 :=
  (ceilingBound g).trans ((treeWeight g).trans (by omega))

theorem readBudget {k : Nat} (h : k ≤ 320) :
    2^226 + (2^228+48)*k < 2^237 := by omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.ScanSize
