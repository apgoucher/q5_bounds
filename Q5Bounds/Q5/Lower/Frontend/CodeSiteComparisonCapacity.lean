import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonShell

/-! # Weighted depth of the numerical comparison

The generated polynomial cap uses its arguments unequally. Counting
eight levels for a left arithmetic argument and eleven for a right one
gives thirty-five and thirty-eight for the full cap. This keeps the
whole translated header under the existing 2000-level test allowance.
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
open MatrixEval (Arg)
open MatrixEval.Limited (bound)
open SetArithmetic (Slots)
open GraphKit (depth_ex depth_and)
open Row.Rejection.Probe
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Search.Reflection.reindex from Q5Bounds.Q5.Lower.Frontend.CodeSearchTermRename
local notation "S" => ArithmeticPath.canonical

def equationExpr : E := pair (.var 9)
  (pair (pair (.lit 0) ((shell .x).read (E.var 10) (.lit 0) (.lit 0) (.lit 0))) (.var 11))

def weight : E → Nat
  | .var _ => 13
  | .lit i => 13+5*i
  | .bin _ a b => max 165 (max (weight a+35) (weight b+38))

theorem exactWeight : weight equationExpr = 1973 := by decide +kernel

variable {B₀ : SortContext sig} {j k : Nat} {p q : Arg B₀}

private def Budget (p : Arg B₀) (j : Nat) :=
  ∀ ⦃m : Nat⦄ (s : Slots B₀ [] m) (x : Fin m),
    depth (SetArithmetic.graph S s x p) ≤ j

private theorem Budget.step (h : Budget p j) :
    Budget (MatrixEval.Limited.succ p) (max 13 (j+5)) := by
  intro m s x
  rw [MatrixEval.Limited.succ,SetArithmetic.graph]
  change depth (ex (andF _ _)) ≤ _
  rw [depth_ex,depth_and,depth_rename]
  have l := h s.up 0
  have b : depth ArithmeticPath.canonical.succ = 7 := by decide +kernel
  omega

private theorem Budget.sum (l : Budget p j) (r : Budget q k) :
    Budget (MatrixEval.Limited.plus p q) (max 89 (max (j+8) (k+11))) := by
  intro m s x
  rw [MatrixEval.Limited.plus,SetArithmetic.graph]
  change depth (ex (ex (andF _ (andF _ _)))) ≤ _
  rw [depth_ex,depth_ex,depth_and,depth_and,depth_rename]
  have a := l s.up.up 1
  have b := r s.up.up 0
  have c : depth ArithmeticPath.canonical.add = 77 := by decide +kernel
  omega

private theorem Budget.prod (l : Budget p j) (r : Budget q k) :
    Budget (MatrixEval.Limited.times p q) (max 141 (max (j+8) (k+11))) := by
  intro m s x
  rw [MatrixEval.Limited.times,SetArithmetic.graph]
  change depth (ex (ex (andF _ (andF _ _)))) ≤ _
  rw [depth_ex,depth_ex,depth_and,depth_and,depth_rename]
  have a := l s.up.up 1
  have b := r s.up.up 0
  have c : depth ArithmeticPath.canonical.mul = 129 := by decide +kernel
  omega

private theorem ceilingNum (j : Nat) :
    Budget (B₀:=B₀) (MatrixEval.Limited.succ (MatrixEval.Limited.numeral j)) (13+5*j) := by
  induction j with
  | zero =>
    have h : Budget (B₀:=B₀) (MatrixEval.Limited.numeral 0) 2 := by
      intro m s x
      rw [MatrixEval.Limited.numeral,SetArithmetic.graph,depth_rename]
      decide +kernel
    exact h.step
  | succ j ih =>
    intro m s x
    rw [MatrixEval.Limited.numeral]
    exact (ih.step s x).trans (by omega)

private theorem budget {s : Slots B₀ [] m} {f : Fin m → Fin n} {ρ : Nat → Arg B₀} {p : E}
    (g : Tree Γ s f ρ p x k) : Budget (bound ρ p) (weight p) := by
  induction g with
  | reg h _ =>
    obtain ⟨i,e,_⟩ := h
    rw [bound,e,weight]
    have u : Budget (B₀:=B₀) (.bvar i) 0 := by
      intro m s x
      rw [SetArithmetic.graph]
      rfl
    exact u.step
  | lit _ _ _ => exact ceilingNum _
  | binary _ _ _ _ l r =>
    rw [bound,weight]
    have t := ((l.prod l).sum (r.prod r)).sum ((l.prod r).sum (l.sum r))
    intro m s x
    exact (t.step s x).trans (by omega)

theorem ceilingBound {s : Slots B₀ [] m} {f : Fin m → Fin n} {ρ : Nat → Arg B₀}
    {p : E} (g : Tree Γ s f ρ p x k) :
    depth (Calc.ceiling s f (bound ρ p)) ≤ weight p :=
  budget g (Search.Reflection.reindex s f).up 0

end Root

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
