import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonCapacity
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedGraphPair

/-! # Pair-expression values up to the weighted depth of a root

A long expression still has a small derivation height. Its guard is
the independent weighted bound proved for that actual expression.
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
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MatrixEval (Arg shift)
open MatrixEval.Limited (bound graph wks exLt top prev operation)
open Row.Rejection.Probe
open SetArithmetic (Slots)
open Calc (cost test Value ScanValue)
open private Row.Rejection.Probe.Calc.sameRead Row.Rejection.Probe.Calc.testBvar
  from Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedCompare

variable {B₀ : SortContext sig} {e k : Nat} {z : Fin n}
  {s : Slots B₀ [] m} {f : Fin m → Fin n} {ρ : Nat → Arg B₀}
  {α β : E}

def simple : E → Prop
  | .bin .pair a b => simple a ∧ simple b
  | .bin _ _ _ => False
  | _ => True

private theorem wide (A : Base Γ) (h : Tree Γ s f ρ α x k)
    (simpOp : simple α) (small : weight α ≤ 1980) : ScanValue Γ s f ρ α x (cost k) := by
  induction k generalizing B₀ m x α with
  | zero => exact ScanValue.small (h.value A (by decide)) le_rfl
  | succ k ih =>
    cases h with
    | reg h nx =>
      obtain ⟨i,e,g⟩ := h
      exact ScanValue.small (Value.register A _ i e g nx) (by unfold cost;omega)
    | lit nx hj t => exact ScanValue.small (Value.literal A hj nx t) (by unfold cost;omega)
    | @binary y z _ u v _ o nx eq l r =>
      cases o with
      | mul | add => exact False.elim simpOp
      | pair =>
        rw [weight] at small
        have left := ih (l.push x) simpOp.1 (by omega)
        have right := ih ((r.push x).push y) simpOp.2 (by omega)
        have sz := (ceilingBound (Tree.node nx eq l r)).trans small
        have a := ScanValue.fromRow .pair (s:=s) (f:=f) (ρ:=ρ) A nx eq left right
          (sz.trans (by decide))
        exact ⟨nx,a.size, AddSeed.pad a.guard (by unfold cost;omega), a.body.pad (by unfold cost;omega)⟩

theorem check (A : Base Γ) (l : Tree Γ s f ρ α x 0) (r : Tree Γ s f ρ β x k)
    (simpOp : simple β) (small : weight β ≤ 1980) (hk : k ≤ 2000) :
    Fits Γ (test s f (MatrixEval.Limited.compareAt ρ α β false)) (2^230) := by
  have t : Fits Γ (test s.bind.bind (Fin.cases x (Fin.cases x f))
      (.equal prev top)) 84 := by
    rw [MatrixEval.Limited.prev,MatrixEval.Limited.top,Row.Rejection.Probe.Calc.testBvar]
    have e := A.facts.data.basis.env
    exact Row.Rejection.Probe.Calc.sameRead e (AddSeed.pad (e.refl x) (by decide))
  exact ((l.value A (by decide)).into ((wide A (r.push x) simpOp small).into t)).pad
    (by unfold cost;omega)

end Root

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
