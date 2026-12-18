import Q5Bounds.Q5.Lower.Frontend.CodeRankEmpty

/-! # Eliminate quotient membership at an empty owner -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Vacant
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)
open Owner (S)
open RawMemberRepresentative (quotientMember)
open RawBisimulation (binary equalityPattern)
open RawEventualHeredity (relation)

abbrev noQuotient : Form S :=
  ((guard top).imp ((quotientMember top (old top)).imp .falsum)).forallFreeTop Kind.raw

theorem without {F : Ctx} {Γ : Assumptions F} {P Q : Desc F}
    (k : formulaRank (P.conj Q) ≤ 18)
    (d : Deduction Γ (((Formula.openBoundTop (σ := language) Kind.raw P).imp .falsum).forallFreeTop Kind.raw) 0 1) :
    Deduction Γ ((Formula.existsE Kind.raw (P.conj Q)).imp .falsum) 100 12 := by
  let E : Form F := Formula.existsE Kind.raw (P.conj Q)
  let b := (Formula.openBoundTop (σ := language) Kind.raw P).conj (Formula.openBoundTop (σ := language) Kind.raw Q)
  let Δ := b :: liftHyps .raw (E :: Γ)
  have m : Deduction Δ b 0 0 := .hyp .here
  obtain ⟨u,ur,uh⟩ := ((Owner.opened (d.weaken E)).weaken b).mp m.left
  let e : Proof (E :: Γ) E := .hyp .here
  refine ⟨(e.exEBound (q := .falsum) u).intro,?_,?_⟩
  · erw [Proof.rank,rank_exEBound]
    change max (max e.rank (max u.rank (max (formulaRank (P.conj Q)) (0+1) + 4)))
      (formulaRank (E.imp .falsum)) ≤ 100
    have er : e.rank = 0 := rfl
    simp only [E,formulaRank,formulaRank_open,sortRank,er] at k ur ⊢
    omega
  · erw [height,height_exEBound]
    change max e.height (u.height + 3) + 1 + 1 ≤ 12
    have eh : e.height = 0 := rfl
    omega

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Vacant
