import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectRoles

/-! # Transport of row conclusions on the seven output variables

The slots used to build the parent code disappear after the guards.
The two interpretations need only agree on the arguments of the result,
even when that result quantifies over further child rows.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
open Q5Bounds.Q5.Lower
open LaverWA0 CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad ap)
open GraphKit (depth depth_and depth_ex)
open Row.MP.Witness.Reach (Base)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private negMap from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericJoinCore
open private resultMap from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericJoined
variable {n d : Nat} {Γ : List (HF.Formula n)}

private def template : Policy → HF.Formula 7
  | .head => .eq 4 1
  | .zero => .eq 4 5
  | .constant v => sign v 4 6
  | .tail => entryF 0 0 1 3 4
  | .next => nextResult 0 1 3 4 6
  | .neg => negResult 0 1 3 4 6
  | .gate g => g.result 0 1 2 3 4 6
  | .add => Rest.Kind.add.two 0 1 2 3 4 6
  | .mul => Rest.Kind.mul.two 0 1 2 3 4 6
  | .eq => Rest.Kind.eq.two 0 1 2 3 4 6
  | .lt => Rest.Kind.lt.two 0 1 2 3 4 6
  | .some => Rest.bindResult false 0 1 2 3 4 5 6
  | .all => Rest.bindResult true 0 1 2 3 4 5 6

private theorem shape (p : Policy) : p.result = rename p.role p.template := by
  cases p with
  | head | zero => rfl
  | constant v => cases v <;> rfl
  | tail => rw [template,entryMap]; rfl
  | next => rw [template,nextResultMap]; rfl
  | neg => rw [template,negMap]; rfl
  | gate g => rw [template,resultMap]; rfl
  | add | mul | eq | lt => rw [template,Rest.Kind.twoMap]; rfl
  | some | all => rw [template,Rest.bindMap]; rfl

private theorem templateSize (p : Policy) : depth p.template ≤ 227 := by
  cases p with
  | head | zero => decide
  | constant v => cases v <;> decide
  | tail => exact (entrySize (by decide : 0 ≤ 1) (0 : Fin 7) 1 3 4).trans (by decide)
  | next => exact (nextResultSize (0 : Fin 7) 1 3 4 6).trans (by decide)
  | neg =>
    have r := entrySize (k:=1) (by decide) (0 : Fin 7).succ (1 : Fin 7).succ (3 : Fin 7).succ 0
    have sm : depth (Row.Propositional.law (HF.Formula.eq (4 : Fin 7).succ (6 : Fin 7).succ)
        (.imp (.eq 0 (6 : Fin 7).succ) .bot)) ≤ 30 := of_decide_eq_true rfl
    rw [template,negResult,depth_ex,depth_and]
    omega
  | gate g => exact (g.resultSize (0 : Fin 7) 1 2 3 4 6).trans (by decide)
  | add | mul | eq | lt =>
    rw [template]
    exact (Rest.Kind.twoSize ..).trans (by decide)
  | some | all => rw [template]; exact Rest.bindSize ..

theorem congr (A : Base Γ) (p : Policy) (ρ σ : Fin (1+p.width) → Fin n)
    (agree : ∀ i : Fin 7, Pf Γ (.eq (ρ (p.role i)) (σ (p.role i))) (2^234))
    (h : Pf Γ (rename ρ p.result) d) : Pf Γ (rename σ p.result) (d+2^235) := by
  have e : Order.AtRank.Agree K Γ (ρ ∘ p.role) (σ ∘ p.role) (2^234+5) :=
    fun i => ⟨pad (agree i) (by decide), pad (Order.AtRank.symm (by decide) A.eq (agree i)) (by decide)⟩
  have sz := templateSize p
  have step := Order.AtRank.congr A.eq p.template (by unfold K; omega) _ _ e (by decide)
  rw [shape p, Line.rename_comp] at h ⊢
  exact pad (ap step h) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
end

