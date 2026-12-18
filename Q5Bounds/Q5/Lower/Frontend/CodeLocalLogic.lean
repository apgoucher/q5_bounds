import Q5Bounds.Q5.Lower.Frontend.CodeGraph

/-! # Witness logic for the transfer and reflection tests

The pure set language uses implication and falsity for conjunction
and existence. The public reflection test instead expects a literal
existential with the hereditary guard on its witness.
-/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

variable {F : Ctx} {Γ : Assumptions F} {r h : Nat}
abbrev Pred (F : Ctx) := Form (.raw :: F)
variable {A P B M : Pred F}

abbrev seek (A P : Pred F) : Form F :=
  ((A.imp (P.imp .falsum)).forallFreeTop Kind.raw).imp .falsum

abbrev evidence (A P : Pred F) : Pred F := A.conj (P.imp .falsum).neg

abbrev both (M P : Pred F) : Pred F := (M.imp (P.imp .falsum)).imp .falsum

private def pack (A P : Pred F) :
    Proof Γ ((seek A P).imp ((evidence A P).existsFreeTop Kind.raw)) := by
  apply Proof.intro
  apply Proof.byContradiction
  refine Proof.mp (.hyp (.there .here)) (.allI (.intro (.intro ?_)))
  have val : Proof (P :: A :: liftHyps .raw (((evidence A P).existsFreeTop Kind.raw).neg :: seek A P :: Γ)) (evidence A P) := .andI (.hyp (.there .here))
    (.notI (.mp (.hyp .here) (.hyp (.there .here))))
  exact Proof.contradiction (Proof.exIHere val) (.hyp (.there (.there .here)))

private def send (A P B M : Pred F) (m : Proof Γ ((B.imp (A.imp M)).forallFreeTop Kind.raw)) :
    Proof Γ (((B.conj (evidence A P)).existsFreeTop Kind.raw).imp (seek A (both M P))) := by
  apply Proof.intro
  apply Proof.intro
  apply Proof.exE (p := B.conj (evidence A P)) (q := .falsum) (.hyp (.there .here))
  let left : Form F := (B.conj (evidence A P)).existsFreeTop Kind.raw
  let right : Form F := (A.imp ((both M P).imp .falsum)).forallFreeTop Kind.raw
  let Δ : Assumptions (.raw::F) := B.conj (evidence A P) :: liftHyps .raw (right :: left :: Γ)
  have witness : Proof Δ (B.conj (evidence A P)) := .hyp .here
  have atM := Proof.allEHere (p := B.imp (A.imp M))
    (((m.weaken left).weaken right).lift .raw |>.weaken (B.conj (evidence A P)))
  have mem := (atM.mp witness.left).mp witness.right.left
  have prior : Proof (right :: left :: Γ) right := .hyp .here
  have against := Proof.allEHere (p := A.imp ((both M P).imp .falsum))
    ((prior.lift .raw).weaken (B.conj (evidence A P)))
  refine (against.mp witness.right.left).mp (.intro ?_)
  exact Proof.contradiction (Proof.mp (.hyp .here) (mem.weaken _)) (witness.right.right.weaken _)

private theorem dist (a b c : Nat) : max a b + c = max (a+c) (b+c) := by omega

theorem packCost (a : formulaRank A ≤ r) (p : formulaRank P ≤ r) :
    Deduction Γ ((seek A P).imp ((evidence A P).existsFreeTop Kind.raw)) (r+20) 24 := by
  refine ⟨pack A P,?_,?_⟩
  · simp only [pack,Proof.byContradiction,Proof.falseE,Proof.notI,Proof.rank_contradiction,
      Proof.rank_exIHere,Proof.rank_andI,Proof.rank,formulaRank_weaken,formulaRank_all,formulaRank_ex,
      seek,evidence,formulaRank,sortRank,dist,max_le_iff]
    repeat' apply And.intro
    all_goals omega
  · simp only [pack,Proof.byContradiction,Proof.falseE,Proof.notI,Proof.height_contradiction,
      Proof.height_exIHere,Proof.height_andI,height]
    omega

set_option maxHeartbeats 500000 in
theorem sendCost (a : formulaRank A ≤ r) (p : formulaRank P ≤ r)
    (b : formulaRank B ≤ r) (m : formulaRank M ≤ r)
    (d : Deduction Γ ((B.imp (A.imp M)).forallFreeTop Kind.raw) r h) :
    Deduction Γ (((B.conj (evidence A P)).existsFreeTop Kind.raw).imp (seek A (both M P)))
      (r+24) (h+24) := by
  have zero : formulaRank ((Formula.falsum : Form F).weakenFree Kind.raw) = 0 := rfl
  obtain ⟨u,ur,uh⟩ := d
  refine ⟨send _ _ _ _ u,?_,?_⟩
  · simp only [send,Proof.exE,rank_contradiction,rank_allEHere,rank_lift,
      rank_left,rank_right,Proof.rank,formulaRank_weaken,formulaRank_all,formulaRank_ex,
      seek,evidence,both,formulaRank,sortRank,dist,max_le_iff]
    repeat' apply And.intro
    all_goals
      first
      | omega
      | erw [rank_allEHere,Proof.rank,rank_lift,Proof.rank]
        simp only [formulaRank,dist,max_le_iff]
        repeat' apply And.intro
        all_goals omega
  · simp only [send,Proof.exE,height_contradiction,height_allEHere,height_lift,
      height_left,height_right,height,dist,max_le_iff]
    repeat' apply And.intro
    all_goals
      first
      | omega
      | erw [height_allEHere,height,height_lift,height]
        omega

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
