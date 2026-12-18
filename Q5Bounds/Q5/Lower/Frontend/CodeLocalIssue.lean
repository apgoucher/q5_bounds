import Q5Bounds.Q5.Lower.Frontend.CodeLocalOwner
import Q5Bounds.Q5.Lower.Frontend.ClassCost

/-! # Extracting an owner from the actual outer declaration test -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open GraphSetup (names)
open private Q5Bounds.Frontend.Source.Forcing.Realize.Critical.project enter from Q5Bounds.Q5.Lower.Frontend.CodeGraph

private abbrev shell (a : Pred Outer.inputs) : Form names :=
  (((a.existsFreeTop Kind.raw).forallFreeTop Kind.cls).forallFreeTop Kind.cls).forallFreeTop Kind.raw

private def narrow {Γ : Assumptions names} {a b c : Pred Outer.inputs}
    (d : Proof Γ (shell (a.conj (b.conj c)))) : Proof Γ (shell (a.conj b)) := by
  let w := (((((d.lift .raw).allEHere).lift .cls).allEHere).lift .cls).allEHere
  refine .allI (.allI (.allI (w.exE ?_)))
  let Δ := a.conj (b.conj c) :: liftHyps .raw (liftHyps .cls (liftHyps .cls (liftHyps .raw Γ)))
  have v : Proof Δ (a.conj (b.conj c)) := .hyp .here
  exact (v.left.andI v.right.left).exIHere

private theorem dist (a b c : Nat) : max a b + c = max (a+c) (b+c) := by omega

set_option maxHeartbeats 500000 in
private theorem narrowCost {Γ : Assumptions names} {a b c : Pred Outer.inputs}
    (k : formulaRank (a.conj (b.conj c)) ≤ 5900)
    (d : Deduction Γ (shell (a.conj (b.conj c))) 5961 105) :
    Deduction Γ (shell (a.conj b)) 5961 128 := by
  obtain ⟨u,ru,hu⟩ := d
  refine ⟨narrow u,?_,?_⟩
  · simp only [formulaRank,max_le_iff] at k
    simp only [narrow,Proof.rank,rank_exE,rank_exIHere,rank_andI,rank_left,
      rank_right,rank_allEHere,rank_lift,formulaRank_all,formulaRank_ex,
      formulaRank,sortRank,dist,max_le_iff]
    repeat' apply And.intro
    all_goals omega
  · simp only [narrow,height,height_exE,height_exIHere,height_andI,height_left,
      height_right,height_allEHere,height_lift]
    omega

private abbrev outerRule := shell ((below (old Outer.subject) top).conj (ScopedFinite.law Outer.desc))

private theorem outerTheorem :
    Deduction context (outerRule.weakenFree Kind.num) 5961 131 := by
  have ht : Outer.test ∈ standard requests := List.mem_append_right _ (.head _)
  have d : Deduction (assumptions (standard requests)) Outer.test.statement 5961 105 :=
    Q5Bounds.Frontend.Source.Forcing.Realize.Critical.project ⟨_,ht,rfl⟩
  have k : formulaRank (ScopedFinite.OuterScheme.packet Outer.subject Outer.desc [Outer.binary]) ≤ 5900 :=
    (ScopedFinite.OuterScheme.packetRank ..).trans (by decide +kernel)
  exact enter (narrowCost k d)

abbrev X : Cls (.cls :: inputScope) := .fvar .here
abbrev ext := .cls :: inputScope
abbrev request (c : Raw inputScope) : Pred inputScope := (below top (old c)).conj eligible
abbrev actual : Pred (.raw :: ext) :=
  (ScopeCalculus.member top (old top)).iff ((below top (old top)).conj
    (Q5Bounds.Frontend.belongs top ((X.weakenFree Kind.raw).weakenFree Kind.raw)))
abbrev issued (c : Raw inputScope) : Pred ext :=
  (below (old (c.weakenFree Kind.cls)) top).conj (actual.forallFreeTop Kind.raw)

theorem issueStart : Deduction (liftHyps .cls context)
    ((issued start).existsFreeTop Kind.raw) 5961 135 := by
  have d := outerTheorem.lift .cls
  apply (((d.allEBound (start.weakenFree Kind.cls)).allEBound X).allEBound X).enlarge
  · decide +kernel
  · exact le_rfl

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
