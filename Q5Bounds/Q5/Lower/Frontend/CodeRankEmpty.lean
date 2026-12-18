import Q5Bounds.Q5.Lower.Frontend.CodeOwnerGuard
import Q5Bounds.Q5.Lower.Frontend.CodeRankGuard

/-! # Declaration of a hereditary empty name in the shared setup -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Vacant
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)

open RankStep (child guarded guardedChildren)
open Owner (S)
abbrev noMembers : Form S :=
  ((child inputScope).imp .falsum).forallFreeTop Kind.raw
private abbrev emptyClass : Form ext := classLaw (.falsum : Pred inputScope)
private abbrev classified := emptyClass :: liftHyps .cls context
private abbrev issuedScope := issued start :: liftHyps .raw classified
private abbrev noChild : Form (.raw :: ext) :=
  ((child ext).imp .falsum).forallFreeTop Kind.raw
private abbrev mark : Form (.raw :: .raw :: ext) :=
  Q5Bounds.Frontend.belongs top ((X.weakenFree Kind.raw).weakenFree Kind.raw)

private theorem noChildAt : Deduction issuedScope noChild 100 12 := by
  let Δ := child ext :: liftHyps .raw issuedScope
  have a : Deduction issuedScope (issued start) 0 0 := .hyp .here
  have c : Deduction classified emptyClass 0 0 := .hyp .here
  have law : Deduction Δ (mark.iff .falsum) 100 5 := by
    have d := (c.lift .raw).weaken (issued start)
    change Deduction issuedScope ((mark.iff .falsum).forallFreeTop Kind.raw) _ _ at d
    apply ((Owner.opened d).weaken (child ext)).enlarge <;> decide +kernel
  obtain ⟨u,ur,uh⟩ := law
  obtain ⟨v,vr,vh⟩ := (Owner.opened a.right).weaken (child ext)
  have empty : Deduction Δ .falsum 100 10 := by
    refine ⟨u.forward.mp ((v.forward.mp (.hyp .here)).right),?_,?_⟩
    · simp only [Proof.rank,rank_forward,rank_right,max_le_iff]
      repeat' apply And.intro
      all_goals first | assumption | decide +kernel | exact vr.trans (by decide +kernel : _ ≤ 100)
    · simp only [height,height_forward,height_right]
      omega
  apply empty.intro.allI.enlarge <;> decide +kernel

theorem rawEmpty : Deduction context (noMembers.existsFreeTop Kind.raw) 5961 144 := by
  apply Owner.byClass (D := .falsum)
  · change Deduction classified (noChild.existsFreeTop Kind.raw) _ _
    apply Owner.replaceBody (issueStart.weaken emptyClass)
    · exact noChildAt.enlarge (by decide) (by decide)
    all_goals decide +kernel
  all_goals decide +kernel

abbrev here := noMembers :: liftHyps .raw context
theorem law : Deduction here noMembers 0 0 := .hyp .here

theorem accessible : Deduction here eligible 100 33 := by
  apply RankStep.guardI
  have m : Deduction (child inputScope :: liftHyps .raw here) (child inputScope) 0 0 := .hyp .here
  obtain ⟨d,dr,dh⟩ := (((Owner.opened law).weaken (child inputScope)).mp m)
  have gd : Deduction (child inputScope :: liftHyps .raw here) (guard top) 100 10 := by
    refine ⟨d.falseE,?_,?_⟩
    · simp only [Proof.falseE,Proof.rank,max_le_iff]
      exact ⟨dr.trans (by decide),by decide⟩
    · simp only [Proof.falseE,height]
      omega
  apply gd.intro.allI.enlarge <;> decide +kernel

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Vacant
