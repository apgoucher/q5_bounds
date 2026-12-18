import Q5Bounds.Frontend.Hilbert
import Q5Bounds.Q5.Lower.Frontend.Meter
import Q5Bounds.Q5.Lower.ReserveHilbert

/-!
# Charging the raw Hilbert proof by height

A proof with local assumptions is translated using one conjunction as
antecedent. Conjunction takes the maximum rank. Introducing an implication
then has a constant local cost, independent of the size of the subproof
in which the assumption was used.
-/

namespace Q5Bounds.Q5.Lower.RawKernel

open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive

namespace ContextProof

variable {F : Ctx} {s : Kind} {Γ : Assumptions F} {c p q : Form F} {R : Nat}

open Q5Bounds.Frontend.Hilbert
export Q5Bounds.Frontend.Hilbert (pack emitOpen)

private theorem rank_weak (p : Form F) (s : Kind) :
    formulaRank (p.weakenFree s) = formulaRank p := by
  let r : VariableRenaming F (s::F) := fun j => .there j
  change formulaRank (p.renameFree r) = _
  rw [show p.renameFree r = p.substituteFree (VariableSubstitution.of_renaming r) from
    (@Formula.substituteMapped_of_renaming language [] F (s::F) r p).symm]
  exact formulaRank_subst p _

private theorem rank_sentence (a : Sentence language) :
    formulaRank (Formula.fromSentence (free := F) a) = formulaRank a := by
  cases F with
  | nil => rfl
  | cons s F =>
    let r : VariableRenaming ([] : Ctx) (s::F) := VariableRenaming.empty
    change formulaRank (a.renameFree r) = _
    rw [show a.renameFree r = a.substituteFree (VariableSubstitution.of_renaming r) from
      (@Formula.substituteMapped_of_renaming language [] [] (s::F) r a).symm]
    exact formulaRank_subst a _

-- Distribute additions before bounding each branch of a maximum.
local macro "bound_cost" : tactic =>
  `(tactic| (
    simp only [← Nat.add_max_add_right, ← Nat.add_max_add_left,
      ← Nat.mul_max_mul_left, Nat.max_le]
    repeat' apply And.intro
    all_goals omega))

private theorem cost_under (d : ProofOf p) (rc : formulaRank c ≤ R) (rp : formulaRank p ≤ R) :
    cost (under c d) ≤ max (cost d) (2*R+40) + 6 := by
  simp only [under,cost,leafCost,formulaRank]
  bound_cost

private theorem cost_app (a : ProofOf (c.imp p)) (f : ProofOf (c.imp (p.imp q)))
    (rc : formulaRank c ≤ R) (rp : formulaRank p ≤ R) (rq : formulaRank q ≤ R) :
    cost (app a f) ≤ max (max (cost a) (cost f)) (2*R+48) + 12 := by
  simp only [app,cost,leafCost,formulaRank]
  bound_cost

private theorem cost_compose (a : ProofOf (c.imp p)) (f : ProofOf (p.imp q))
    (rc : formulaRank c ≤ R) (rp : formulaRank p ≤ R) (rq : formulaRank q ≤ R) :
    cost (compose a f) ≤ max (max (cost a) (cost f)) (2*R+48) + 18 := by
  simp only [compose,app,under,cost,leafCost,formulaRank]
  bound_cost

private theorem cost_curry (d : ProofOf ((c.conj p).imp q))
    (rc : formulaRank c ≤ R) (rp : formulaRank p ≤ R) (rq : formulaRank q ≤ R) :
    cost (curry d) ≤ max (cost d) (2*R+64) + 30 := by
  simp only [curry,app,under,cost,leafCost,formulaRank]
  bound_cost

private theorem cost_general {a : Form (s::F)} (d : ProofOf ((c.weakenFree s).imp a))
    (rc : formulaRank c ≤ R) (ra : formulaRank a ≤ R) :
    cost (general d) ≤ max (cost d) (2*R+64) + 27 := by
  simp only [general,compose,app,under,cost,leafCost,Formula.forallFreeTop,
    Formula.abstractFreeTop,formulaRank,formulaRank_subst,rank_weak]
  bound_cost

open Frontend

private theorem cost_castGoal (e : p = q) (t : ProofOf p) :
    cost (castGoal e t) = cost t := by
  subst q
  rfl

private theorem project (i : Ref Γ p) (small : formulaRank (pack Γ) ≤ R) :
    formulaRank p ≤ R ∧ cost (projection i) ≤ 2*R + 64*(Γ.length+1) := by
  induction i with
  | here =>
    rw [pack,formulaRank,Nat.max_le] at small
    refine ⟨small.2,?_⟩
    simp only [projection,cost,leafCost,pack,formulaRank,List.length_cons]
    omega
  | @there Γ p a i ih =>
    rw [pack,formulaRank,Nat.max_le] at small
    obtain ⟨rp,paid⟩ := ih small.1
    let l : ProofOf (((pack Γ).conj a).imp (pack Γ)) :=
      .logical_axiom (.conjunction_elim_left _ _)
    have rl : formulaRank ((pack Γ).conj a) ≤ R := by rwa [formulaRank,Nat.max_le]
    rw [projection,List.length_cons]
    refine ⟨rp,(cost_compose l _ rl small.1 rp).trans ?_⟩
    have price : cost l ≤ 2*R + 32 := by
      simp only [l,cost,leafCost,formulaRank]
      omega
    omega

/-- The rank and height are computed on frontend terms. The bound
applies to the specific derivation emitted by `emitOpen`. -/
theorem cost_emitOpen (d : Proof Γ p) (rank : d.rank ≤ R)
    (small : formulaRank (pack Γ) ≤ R) :
    formulaRank p ≤ R ∧ cost (emitOpen d) ≤ 2*R + 64*(2*d.height + Γ.length + 1) := by
  induction d with
  | hyp i => simpa only [emitOpen,Proof.height,Nat.mul_zero,Nat.zero_add] using project i small
  | @logical F Γ p ax =>
    let t : ProofOf p := .logical_axiom ax
    rw [Proof.rank] at rank
    rw [emitOpen,Proof.height]
    refine ⟨rank,(cost_under t small rank).trans ?_⟩
    rw [show cost t = 24 + 2*formulaRank p from rfl]
    omega
  | @theory F Γ a ax =>
    let t : HilbertDerivation Core F (Formula.fromSentence a) := .theory_axiom ax
    rw [Proof.rank] at rank
    have rp := (rank_sentence (F := F) a).le.trans rank
    rw [emitOpen,Proof.height]
    refine ⟨rp,(cost_under t small rp).trans ?_⟩
    rw [show cost t = 24 + 2*formulaRank a from rfl]
    omega
  | @mp F Γ p q f a right left =>
    rw [Proof.rank,Nat.max_le] at rank
    obtain ⟨rp,paid⟩ := left rank.1 small
    obtain ⟨rf,paid'⟩ := right rank.2 small
    have rq : formulaRank q ≤ R := by rw [formulaRank] at rf; omega
    rw [emitOpen,Proof.height]
    refine ⟨rq,(cost_app _ _ small rp rq).trans ?_⟩
    omega
  | @intro F Γ p q b ih =>
    rw [Proof.rank,Nat.max_le] at rank
    have rp : formulaRank p ≤ R := by have := rank.2; rw [formulaRank] at this; omega
    have body := ih rank.1 (by rw [pack,formulaRank]; exact Nat.max_le.mpr ⟨small,rp⟩)
    rw [List.length_cons] at body
    obtain ⟨rq,paid⟩ := body
    rw [emitOpen,Proof.height]
    have lift : max (cost (emitOpen b)) (2*R+64) + 30 ≤
        2*R + 64*(2*(b.height+1)+Γ.length+1) := by omega
    exact ⟨rank.2,(cost_curry (emitOpen b) small rp rq).trans lift⟩
  | @allI F s Γ a b ih =>
    rw [Proof.rank,Nat.max_le] at rank
    obtain ⟨ra,paid⟩ := ih rank.1 (by rwa [pack_lift,rank_weak])
    simp only [liftHyps,List.length_map] at paid
    rw [emitOpen,Proof.height]
    refine ⟨rank.2,(cost_general _ small ra).trans ?_⟩
    rw [cost_castGoal]
    unfold liftHyps
    omega
  | @subst F G Γ p σ b ih =>
    rw [Proof.rank] at rank
    rw [pack_subst,Formula.substituteFree,formulaRank_subst] at small
    obtain ⟨rp,paid⟩ := ih rank small
    erw [emitOpen,Proof.height,List.length_map,cost_castGoal,cost]
    exact ⟨by rwa [Formula.substituteFree,formulaRank_subst], by omega⟩
  | @weaken F Γ p b a ih =>
    rw [Proof.rank] at rank
    have sep := small
    rw [pack,formulaRank,Nat.max_le] at sep
    obtain ⟨rp,paid⟩ := ih rank sep.1
    rw [emitOpen,Proof.height,List.length_cons]
    let l : ProofOf (((pack Γ).conj a).imp (pack Γ)) :=
      .logical_axiom (.conjunction_elim_left _ _)
    refine ⟨rp,(cost_compose l _ small sep.1 rp).trans ?_⟩
    have price : cost l ≤ 2*R + 32 := by
      simp only [l,cost,leafCost,formulaRank]
      omega
    omega
  | @strengthen F s Γ p b ih =>
    rw [Proof.rank] at rank
    obtain ⟨rp,paid⟩ := ih rank (by rwa [pack_lift,rank_weak])
    rw [rank_weak] at rp
    simp only [liftHyps,List.length_map] at paid
    erw [emitOpen,Proof.height,cost,cost_castGoal]
    unfold liftHyps
    exact ⟨rp,by omega⟩

end ContextProof
end Q5Bounds.Q5.Lower.RawKernel

namespace Q5Bounds.Frontend.Proof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive MoveLive.Source RawKernel

variable {F : Ctx} {p : Form F}

theorem cost_emit (d : Proof [] p) : cost d.emit ≤ d.budget := by
  have paid := (ContextProof.cost_emitOpen d le_rfl (by rw [Hilbert.pack,formulaRank]; omega)).2
  simp only [List.length_nil] at paid
  unfold budget
  change max 24 (cost (Hilbert.emitOpen d)) + 6 ≤ _
  omega

end Q5Bounds.Frontend.Proof
