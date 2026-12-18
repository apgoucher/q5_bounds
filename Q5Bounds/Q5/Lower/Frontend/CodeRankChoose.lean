import Q5Bounds.Q5.Lower.Frontend.CodeRankQuotient

/-! # A ground existential from a literal empty declaration -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Vacant
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)

open VonNeumannArithmetic (ex)

private theorem dist (a b c : Nat) : max a b + c = max (a+c) (b+c) := by omega

private theorem choose {F : Ctx} {Γ : Assumptions F} {D A P : Pred F}
    (kd : formulaRank D ≤ 100) (ka : formulaRank A ≤ 100) (kp : formulaRank P ≤ 100)
    (w : Deduction Γ (D.existsFreeTop Kind.raw) 5961 144)
    (a : Deduction (D :: liftHyps .raw Γ) A 100 33)
    (p : Deduction (D :: liftHyps .raw Γ) P 100 15) :
    Deduction Γ (seek A P) 5961 145 := by
  obtain ⟨d,dr,dh⟩ := w
  obtain ⟨u,ur,uh⟩ := a
  obtain ⟨v,vr,vh⟩ := p
  let test : Pred F := A.imp (P.imp .falsum)
  let against : Pred F := Formula.weakenFree (σ := language) Kind.raw (test.forallFreeTop Kind.raw : Form F)
  let Δ := against :: D :: liftHyps .raw Γ
  let no : Proof Δ against := .hyp .here
  let body : Proof (D :: liftHyps .raw Γ) (against.imp .falsum) :=
    .intro (((Proof.allEHere (p := test) no).mp (u.weaken against)).mp (v.weaken against))
  refine ⟨d.exE (q := seek A P) body,?_,?_⟩
  · erw [rank_exE]
    change max d.rank (max body.rank (max (formulaRank D) (formulaRank (seek A P) + 1) + 4)) ≤ 5961
    have n : no.rank = 0 := rfl
    simp only [body,rank_allEHere,Proof.rank,n,against,test,formulaRank_weaken,
      formulaRank_all,formulaRank,dist,max_le_iff]
    repeat' apply And.intro
    all_goals omega
  · erw [height_exE]
    change max d.height (body.height + 3) + 1 ≤ 145
    have n : no.height = 0 := rfl
    simp only [body,height_allEHere,height,n]
    omega

abbrev emptySet : HF.Formula 0 := ex (VonNeumannArithmetic.empty 0)

theorem groundEmpty : Deduction context (ambient emptySet Fin.elim0) 5961 145 := by
  change Deduction context (seek eligible noQuotient) 5961 145
  exact choose (D := noMembers) (A := eligible) (P := noQuotient)
    (by decide) (by decide) noQuotientRank rawEmpty accessible vacant

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Vacant
end
