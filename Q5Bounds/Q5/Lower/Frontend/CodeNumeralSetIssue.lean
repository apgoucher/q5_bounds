import Q5Bounds.Q5.Lower.Frontend.CodeNumeralSetBase

/-! # Declaring the class of guarded numeral names below the starting node -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive.NumeralSet
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction hiding below
open Line.Ground (old)
open RawAccessibleNames (guard)
open Proof
open Source.Forcing.Realize.Critical
variable {F G : Ctx} {Γ : Assumptions F}

open GraphKit
open Uniform (inputScope)
open Local (ext issued issueStart actual)
open Local.Owner ( m c belongsX compareCost byClass replaceBody)
open private Q5Bounds.Q5.Lower.GraphKit.transitivity from Q5Bounds.Q5.Lower.GraphFacts

abbrev desc (F : Ctx) : Form (.raw :: F) := (literal .here).existsFreeTop Kind.num
abbrev request : Form (.raw :: inputScope) := (below top (old start)).conj (desc inputScope)
abbrev issuedClass := classLaw request
abbrev classified := issuedClass :: liftHyps .cls context
abbrev published := issued start :: liftHyps .raw classified
abbrev check := liftHyps .raw published
abbrev selected : Form Local.Owner.F :=
  (below top c).conj (desc (.raw :: ext))

private theorem classShift : issuedClass.weakenFree Kind.raw =
    (belongsX.iff selected).forallFreeTop Kind.raw := by
  rw [issuedClass,classLaw,weaken_forall]
  apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
  refine congrArg₂ Formula.iff rfl (congrArg₂ Formula.conj rfl ?_)
  change ((desc inputScope).renameFree
    (VariableRenaming.lift (VariableRenaming.weaken Kind.cls))).renameFree
    (VariableRenaming.lift (VariableRenaming.weaken Kind.raw)) = desc (.raw :: ext)
  rw [desc,renameLiteral,renameLiteral]; rfl

private theorem readClass : Deduction check (belongsX.iff selected) 5961 120 := by
  have init : Deduction classified issuedClass 0 0 := .hyp .here
  have d := (init.lift .raw).weaken (issued start)
  rw [classShift] at d
  apply (Local.Owner.opened d).enlarge <;> decide +kernel

private theorem trans :
    Deduction check ((below top c).imp ((below c (old top)).imp (below top (old top)))) 5961 120 := by
  have ht : Test.deduction Q5Bounds.Q5.Lower.GraphKit.transitivity ∈ standard requests :=
    List.mem_append_left _ (.tail _ (.tail _ (.head _)))
  have d := (((((test ht).lift .cls).weaken issuedClass).lift .raw).weaken (issued start)).lift .raw
  apply (((d.allEBound (old top)).allEBound c).allEBound top).enlarge <;> decide +kernel

private theorem point : Deduction check (m.iff selected) 5961 132 := by
  have i : Deduction published (issued start) 0 0 := .hyp .here
  have d : Deduction check actual 5961 120 := by
    apply (Local.Owner.opened i.right).enlarge <;> decide +kernel
  have a : Deduction check (below c (old top)) 5961 120 := by
    apply (i.left.lift .raw).enlarge <;> decide +kernel
  apply compareCost (M:=m) (X:=belongsX) (A:=below top c) (B:=below top (old top))
    (P:=desc (.raw :: ext)) d readClass a trans
  all_goals decide +kernel

abbrev node : Raw (.raw :: .raw :: inputScope) := old (old start)
abbrev bounded : Form (.raw :: inputScope) :=
  ((member top (old top)).iff ((below top node).conj (desc (.raw :: inputScope)))).forallFreeTop Kind.raw

open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets

private theorem shiftBounded :
    (bounded.existsFreeTop Kind.raw : Form inputScope).weakenFree Kind.cls =
      ((m.iff selected).forallFreeTop Kind.raw).existsFreeTop Kind.raw := by
  change (Formula.existsFreeTop (σ:=language) Kind.raw bounded).renameFree
    (VariableRenaming.weaken Kind.cls) = _
  rw [Q5Bounds.Frontend.Sets.rename_exists,bounded,rename_forall]
  apply congrArg (Formula.existsFreeTop (σ:=language) Kind.raw)
  apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
  exact congrArg₂ Formula.iff rfl (congrArg₂ Formula.conj rfl
    (renameLiteral (F:=.raw :: .raw :: inputScope) (G:=Local.Owner.F)
      (VariableRenaming.lift (VariableRenaming.lift
      (VariableRenaming.weaken Kind.cls))) .here))

theorem allocate : Deduction context (bounded.existsFreeTop Kind.raw) 5961 144 := by
  apply byClass (D:=request)
  · rw [shiftBounded]
    have t : Deduction published ((m.iff selected).forallFreeTop Kind.raw) 5961 133 := by
      apply point.allI.enlarge <;> decide +kernel
    apply replaceBody (issueStart.weaken issuedClass) t
    all_goals decide +kernel
  all_goals decide +kernel

end Q5Bounds.Frontend.SetProof.Positive.NumeralSet
end
