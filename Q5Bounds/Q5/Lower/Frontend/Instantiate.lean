import Q5Bounds.Q5.Lower.Frontend.BinderCost
import Q5Bounds.Q5.Lower.GraphTests

/-! Simultaneous instantiation of a graph test, keeping the original
parameters and hypotheses fixed. -/
namespace Q5Bounds.Frontend
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open GraphKit (quantify before after)
variable {F G U : Ctx} {s : Kind} {Γ : Assumptions F}

def fill : {U : Ctx} → Actual U F → Actual (U ++ F) F
  | [], _ => fun j => .fvar j
  | _ :: _, σ => fun j => match j with
    | .here => σ .here
    | .there k => fill (fun i => σ (.there i)) k

theorem fill_before (σ : Actual U F) (i : Variable U s) :
    fill σ (before F i) = σ i := by
  induction i with
  | here => rfl
  | there i ih => exact ih (fun k => σ (.there k))

theorem fill_after (σ : Actual U F) (i : Variable F s) :
    fill σ (after U i) = Term.fvar i := by
  induction U with
  | nil => rfl
  | cons u U ih => exact ih (fun k => σ (.there k))

theorem inst_subst (P : Form U) (ρ : Actual U G) (σ : Actual G F) :
    (inst P ρ).substituteFree σ =
      inst P (fun i => (ρ i).substituteMapped VariableSubstitution.boundId σ) := by
  simp only [inst,Formula.substituteFree,Formula.substitute,Substitution.free_map]
  rw [Formula.substituteMapped_comp]
  congr 1

private def lifts (Γ : Assumptions F) : (U : Ctx) → Assumptions (U ++ F)
  | [] => Γ
  | i :: U => liftHyps i (lifts Γ U)

private theorem restore (Γ : Assumptions F) (σ : Actual U F) :
    (lifts Γ U).map (fun a => a.substituteFree (fill σ)) = Γ := by
  induction U with
  | nil =>
    change Γ.map (fun a => a.substituteMapped VariableSubstitution.boundId VariableSubstitution.freeId) = Γ
    simp
  | cons s U ih =>
    simp only [lifts,liftHyps,List.map_map]
    refine Eq.trans ?_ (ih (fun i => σ (.there i)))
    apply congrArg (fun f => List.map f (lifts Γ U))
    funext a
    change (a.weakenFree s).substituteFree (fill σ) = _
    rw [show a.weakenFree s = inst a (VariableSubstitution.of_renaming (VariableRenaming.weaken s))
      from (Formula.substituteMapped_of_renaming (VariableRenaming.weaken s) a).symm,inst_subst]
    rfl

namespace Proof

private def reopen (U : Ctx) (P : Form (U ++ F)) (d : Proof Γ (quantify F U P)) :
    Proof (lifts Γ U) P := by
  induction U with
  | nil => exact d
  | cons i U ih =>
    exact allEHere (p := P) ((ih (P.forallFreeTop i) d).lift i)

def specialise (U : Ctx) (P : Form (U ++ F)) (σ : Actual U F)
    (d : Proof Γ (quantify F U P)) : Proof Γ (P.substituteFree (fill σ)) :=
  restore Γ σ ▸ subst (fill σ) (reopen U P d)

private theorem reopen_cost (U : Ctx) (P : Form (U ++ F)) (d : Proof Γ (quantify F U P)) :
    (reopen U P d).height = d.height + 2 * U.length ∧
    (reopen U P d).rank ≤ max d.rank (formulaRank P + 2 * U.length + 1) := by
  induction U with
  | nil => exact ⟨rfl, Nat.le_max_left _ _⟩
  | cons i U ih =>
    let t := reopen U (P.forallFreeTop i) d
    obtain ⟨h, r⟩ := ih (P.forallFreeTop i) d
    rw [formulaRank_all] at r
    change (allEHere (p := P) (t.lift i)).height = _ ∧ (allEHere (p := P) (t.lift i)).rank ≤ _
    rw [height_allEHere, height_lift, rank_allEHere, rank_lift, List.length_cons]
    change t.height = d.height + _ at h
    change t.rank ≤ max d.rank _ at r
    omega

private theorem metrics_cast {Δ : Assumptions F} {p : Form F} (e : Δ = Γ) (d : Proof Δ p) :
    (e ▸ d : Proof Γ p).height = d.height ∧ (e ▸ d : Proof Γ p).rank = d.rank := by
  cases e
  exact ⟨rfl, rfl⟩

theorem specialise_cost (U : Ctx) (P : Form (U ++ F)) (σ : Actual U F)
    (d : Proof Γ (quantify F U P)) :
    (specialise U P σ d).height = d.height + 2 * U.length + 1 ∧
    (specialise U P σ d).rank ≤ max d.rank (formulaRank P + 2 * U.length + 1) := by
  have paid := metrics_cast (restore Γ σ) (subst (fill σ) (reopen U P d))
  unfold specialise
  rw [paid.1, paid.2, height, rank, (reopen_cost U P d).1]
  exact ⟨rfl, (reopen_cost U P d).2⟩

end Proof
end Q5Bounds.Frontend
