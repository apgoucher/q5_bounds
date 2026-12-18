import Q5Bounds.Q5.Lower.Frontend.UniformRank
import Q5Bounds.Q5.Lower.RootReject

/-! # Opening the rejection test in the proof-producing frontend

A failed disjunctive search rules out a certificate for either test.
The two projections preserve the certificate's own search bound. In
particular there is no bound on the search encoded in the proof script.
-/
namespace Q5Bounds.Frontend.Uniform
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Proof (rank height notI contradiction)
open MatrixEval
open private Test includeLeft includeRight atOutput rejectAt height_left height_right
  from Q5Bounds.Q5.Lower.Frontend.Uniform
open private rank_includeLeft rank_includeRight rank_atOutput rank_num
  from Q5Bounds.Q5.Lower.Frontend.UniformRank

variable {G : Ctx} {Γ : Assumptions G}

private theorem dist (x y z : Nat) : max x y + z = max (x + z) (y + z) := by omega

private def ruleLeft (a b : Test G) (d : Proof Γ (Formula.existsE (σ := language) Kind.num (a.disj b)).neg) :
    Proof Γ (Formula.existsE (σ := language) Kind.num a).neg :=
  .notI (.contradiction (includeLeft a b (.hyp .here)) (d.weaken _))

private def ruleRight (a b : Test G) (d : Proof Γ (Formula.existsE (σ := language) Kind.num (a.disj b)).neg) :
    Proof Γ (Formula.existsE (σ := language) Kind.num b).neg :=
  .notI (.contradiction (includeRight a b (.hyp .here)) (d.weaken _))

private theorem leftCost (a b : Test G) (d : Proof Γ (Formula.existsE (σ := language) Kind.num (a.disj b)).neg) :
    (ruleLeft a b d).rank ≤ max d.rank (max (formulaRank a) (formulaRank b) + 5) ∧
    (ruleLeft a b d).height ≤ max 10 (d.height + 4) := by
  unfold ruleLeft notI
  simp only [rank,height,contradiction,rank_includeLeft,height_left,formulaRank,rank_num]
  generalize formulaRank a = i
  generalize formulaRank b = j
  simp only [Nat.zero_max,Nat.max_zero,dist,max_le_iff]
  repeat' apply And.intro
  all_goals omega

private theorem rightCost (a b : Test G) (d : Proof Γ (Formula.existsE (σ := language) Kind.num (a.disj b)).neg) :
    (ruleRight a b d).rank ≤ max d.rank (max (formulaRank a) (formulaRank b) + 5) ∧
    (ruleRight a b d).height ≤ max 10 (d.height + 4) := by
  unfold ruleRight notI
  simp only [rank,height,contradiction,rank_includeRight,height_right,formulaRank,rank_num]
  generalize formulaRank a = i
  generalize formulaRank b = j
  simp only [Nat.zero_max,Nat.max_zero,dist,max_le_iff]
  repeat' apply And.intro
  all_goals omega

variable {Δ : Assumptions inputScope}

structure Checked (Γ : Assumptions G) (p : Form G) (r h : Nat) where
  proof : Proof Γ p
  rank : proof.rank ≤ r
  height : proof.height ≤ h

private abbrev absent (a : Test G) : Form G :=
  (Formula.existsE (σ := language) Kind.num a).neg

private def projections (a b : Test G) (d : Proof Γ (absent (a.disj b))) (r t : Nat)
    (ha : formulaRank a ≤ r) (hb : formulaRank b ≤ t) :
    Checked Γ (absent a) (max d.rank (max r t + 5)) (max 10 (d.height + 4)) ×
    Checked Γ (absent b) (max d.rank (max r t + 5)) (max 10 (d.height + 4)) := by
  have l := leftCost a b d
  have u := rightCost a b d
  have m := max_le_max (le_refl d.rank) (Nat.add_le_add_right (max_le_max ha hb) 5)
  exact ⟨⟨_,l.1.trans m,l.2⟩,⟨_,u.1.trans m,u.2⟩⟩

private theorem point (a : Table) :
    formulaRank (atOutput (atInput a) input) ≤ formulaRank a := by
  rw [rank_atOutput,rank_atInput]

/-- Split at the level of the two compiled tables, retaining the
actual proof and both estimates on each side. -/
def exclusions (a b : Table) (d : Proof Δ (noRejection (a.disj b))) :
    Checked Δ (noRejection a) (max d.rank (max (formulaRank a) (formulaRank b) + 5))
      (max 10 (d.height + 4)) ×
    Checked Δ (noRejection b) (max d.rank (max (formulaRank a) (formulaRank b) + 5))
      (max 10 (d.height + 4)) :=
  projections (Γ := Δ) (atOutput (atInput a) input) (atOutput (atInput b) input)
    d _ _ (point a) (point b)

end Q5Bounds.Frontend.Uniform
