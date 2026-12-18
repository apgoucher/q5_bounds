import Q5Bounds.Q5.Lower.Frontend.Instantiate
import Q5Bounds.Q5.Lower.Frontend.SourceReplay
import Q5Bounds.Q5.Lower.Frontend.CodeLineInvariant

/-! # Instantiating a universally quantified block under a branch -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open GraphKit (quantify quantify_rank)

variable {F G B : Ctx} {n k d : Nat} {Γ : Assumptions F}

def send (ρ : Actual G F) (x : Raw G) :=
  x.substituteMapped VariableSubstitution.boundId ρ

private theorem abstractTerm {s : Kind} (i : Kind) (x : Expr F s) :
    (x.weakenFree i).substituteMapped (VariableSubstitution.abstractBound (σ := language) i)
      VariableSubstitution.abstractFreeTop = x.weakenBound i := by
  induction x using Term.rec (motive_2 := fun k (a : Arguments language [] F k) =>
    (a.weakenFree i).substituteMapped (VariableSubstitution.abstractBound (σ := language) i)
      VariableSubstitution.abstractFreeTop = a.weakenBound i) with
  | bvar j => cases j
  | fvar => rfl
  | app f a ih => exact congrArg (Term.app f) ih
  | nil => rfl
  | cons x a ih jh => exact congrArg₂ Arguments.cons ih jh

private theorem oneBinder {i : Kind} (p : Form (i :: G)) (ρ : Actual G F) :
    inst (p.forallFreeTop i) ρ = (inst p (VariableSubstitution.liftFree i ρ)).forallFreeTop i := by
  simp only [inst,Formula.substituteFree,Formula.forallFreeTop,Formula.abstractFreeTop,
    Formula.substitute,Substitution.abstractFreeTop,Substitution.free_map,Formula.substituteMapped]
  rw [Formula.substituteMapped_comp,Formula.substituteMapped_comp]
  congr 2
  funext s v
  cases v with
  | here => rfl
  | there v => exact (abstractTerm i (ρ v)).symm

def extend (ρ : Actual G F) : (B : Ctx) → Actual (B ++ G) (B ++ F)
  | [] => ρ
  | i :: B => VariableSubstitution.liftFree i (extend ρ B)

theorem universal (ρ : Actual G F) (p : Form (B ++ G)) :
    inst (quantify G B p) ρ = quantify F B (inst p (extend ρ B)) := by
  induction B with
  | nil => rfl
  | cons i B ih =>
    rw [quantify,ih,quantify]
    exact congrArg (quantify F B) (oneBinder p (extend ρ B))

private theorem openAt {p : Form (B ++ G)} (ρ : Actual G F) (τ : Actual B F)
    (h : Deduction Γ (inst (quantify G B p) ρ) k d) :
    Deduction Γ (inst p (fun j => (extend ρ B j).substituteMapped
      VariableSubstitution.boundId (fill τ)))
      (max k (formulaRank p + 2 * B.length + 1)) (d + 2 * B.length + 1) := by
  rw [universal] at h
  obtain ⟨a,r,w⟩ := h
  obtain ⟨height,rank⟩ := Proof.specialise_cost B (inst p (extend ρ B)) τ a
  have eq : formulaRank (inst p (extend ρ B)) = formulaRank p :=
    formulaRank_subst p (.free_map (extend ρ B))
  rw [eq] at rank
  have out : Deduction Γ ((inst p (extend ρ B)).substituteFree (fill τ))
      (max k (formulaRank p + 2 * B.length + 1)) (d + 2 * B.length + 1) :=
    ⟨_,rank.trans (max_le_max r le_rfl),height.le.trans
      (Nat.succ_le_succ (Nat.add_le_add_right w _))⟩
  rw [inst_subst] at out
  exact out

end Q5Bounds.Frontend.CodeInduction.Line
end

