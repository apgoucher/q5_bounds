import Q5Bounds.Q5.Lower.Frontend.CodeLocalRank
import Q5Bounds.Q5.Lower.Frontend.CodeOwnerAt
import Q5Bounds.Q5.Lower.Frontend.ForcingHeadGraphLevel

/-! # Guarded graph values on all literal members of the source level

A raw edge out of a guarded child carries the guard to its target
by one of the essential tests. The raw level and all its child
witnesses use the same key in the initial context. -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.GraphDomain
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof
open RawAccessibleNames (guard)
open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open private Local.Owner.renameGuard from Q5Bounds.Q5.Lower.Frontend.CodeOwnerNames

abbrev candidate : Pred inputScope := low.conj eligible
abbrev value : Pred inputScope := (Owner.arc.conj (guard top)).existsFreeTop Kind.raw
abbrev source := candidate :: liftHyps .raw context
abbrev target := Owner.arc :: liftHyps .raw source

private theorem live : Deduction target (guard top) 5961 122 := by
  let lifted := candidate.weakenFree Kind.raw
  have f : Deduction target Owner.first 5961 116 :=
    ((((startEdge.lift .raw).lift .raw).weaken lifted).weaken Owner.arc)
  have e : Deduction target Owner.arc 0 0 := .hyp .here
  have t := (((Owner.guardTransferAt.weaken lifted).weaken Owner.arc).mp e).mp f
  have a : Deduction source candidate 0 0 := .hyp .here
  have b : Deduction target (eligible.weakenFree Kind.raw) 5961 120 := by
    apply ((a.right.lift .raw).weaken Owner.arc).enlarge <;> decide +kernel
  exact across (by decide +kernel) (by decide +kernel) t b

theorem total : Deduction context ((candidate.imp value).forallFreeTop Kind.raw) 5961 142 := by
  have a : Deduction source candidate 0 0 := .hyp .here
  have b : Deduction source imageExists 5961 136 := by
    apply (((Owner.opened totality).weaken candidate).mp a.left).enlarge <;> decide +kernel
  have e : Deduction target Owner.arc 0 0 := .hyp .here
  have c : Deduction source value 5961 140 := by
    apply Owner.replaceBody (D:=Owner.arc) b
    · apply (e.andI live).enlarge <;> decide +kernel
    all_goals decide +kernel
  apply c.intro.allI.enlarge <;> decide +kernel

abbrev opened := description :: liftHyps .raw context
abbrev atChild := RankStep.child inputScope :: liftHyps .raw opened
abbrev holds : Pred (.raw :: inputScope) :=
  ((edge (((key.weakenFree Kind.raw).weakenFree Kind.raw).weakenFree Kind.raw)
      (old top) top).conj (guard top)).existsFreeTop Kind.raw
abbrev covers : Pred inputScope :=
  ((RankStep.child inputScope).imp holds).forallFreeTop Kind.raw
abbrev packet : Pred inputScope := description.conj (eligible.conj covers)

private theorem raw : Deduction opened description 0 0 := .hyp .here

private theorem member : Deduction atChild accepts 100 6 := by
  obtain ⟨d,r,h⟩ := (Owner.opened raw).weaken (RankStep.child inputScope)
  refine ⟨d.forward.mp (.hyp .here),?_,?_⟩
  · rw [Proof.rank,rank_forward,Proof.rank]
    simp only [max_le_iff]
    repeat' apply And.intro
    all_goals first | decide +kernel | exact r.trans (by decide +kernel : _ ≤ 100)
  · rw [height,height_forward,height]
    omega

theorem guarded : Deduction opened eligible 100 33 := by
  apply RankStep.guardI
  apply member.right.intro.allI.enlarge <;> decide +kernel

private theorem shift :
    ((((candidate.imp value).forallFreeTop Kind.raw : Form inputScope).weakenFree Kind.raw) :
      Form (.raw :: inputScope)) = (accepts.imp holds).forallFreeTop Kind.raw := by
  rw [weaken_forall]
  let r : VariableRenaming inputScope (.raw :: inputScope) := VariableRenaming.weaken Kind.raw
  apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
  refine congrArg₂ Formula.imp (congrArg₂ Formula.conj rfl (Local.Owner.renameGuard r)) ?_
  change value.renameFree (VariableRenaming.lift r) = _
  rw [value,Q5Bounds.Frontend.Sets.rename_exists]
  apply congrArg (Formula.existsFreeTop (σ:=language) Kind.raw)
  exact congrArg₂ Formula.conj rfl (Local.Owner.renameGuard (G:=.raw :: inputScope)
    (H:=.raw :: .raw :: inputScope) (VariableRenaming.lift r))

theorem edges : Deduction opened covers 5961 151 := by
  have t := (total.lift .raw).weaken description
  rw [shift] at t
  have q := ((Owner.opened t).weaken (RankStep.child inputScope)).mp member
  apply q.intro.allI.enlarge <;> decide +kernel

theorem domainWithEdges :
    Deduction context (packet.existsFreeTop Kind.raw) 5961 161 := by
  have h : Deduction opened packet 5961 154 := by
    apply (raw.andI (guarded.andI edges)).enlarge <;> decide +kernel
  obtain ⟨x,kx,hx⟩ := domain
  obtain ⟨y,ky,hy⟩ := h
  refine ⟨x.exE y.exIHere,?_,?_⟩
  · erw [rank_exE,rank_exIHere]
    simp only [max_le_iff]
    repeat' apply And.intro
    all_goals first | assumption | decide +kernel
  · erw [height_exE,height_exIHere]
    omega

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.GraphDomain
end
