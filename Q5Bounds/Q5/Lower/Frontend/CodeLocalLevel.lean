import Q5Bounds.Q5.Lower.Frontend.CodeGraph
import Q5Bounds.Q5.Lower.Frontend.CodeLocalPattern

/-! # Interpreting the level name in the returned existential -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open private substAll from Q5Bounds.Q5.Lower.Frontend.CodeLocalPattern

variable {Γ : Assumptions inputScope} {r h : Nat} {w z : Raw inputScope}

abbrev leftCut := GraphSetup.left.weakenFree Kind.num
abbrev upperCut := GraphSetup.follow.weakenFree Kind.num

abbrev eligible := guard (top : Raw (.raw::inputScope))

theorem inHierarchy {t : Test} (ht : t ∈ fixedHierarchyTests) : t ∈ standard requests := by
  have st : t ∈ stageTests :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ht))
  exact inOrders (List.mem_append_right _ (List.mem_append_right _ st))

theorem inLevel {t : Test} (ht : t ∈ levelTests) : t ∈ standard requests :=
  inHierarchy (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ht)))

theorem inRank {t : Test} (ht : t ∈ functionTests rankFormula) : t ∈ standard requests :=
  inHierarchy (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ht)))

theorem limits : Deduction context (edge key leftCut cutoff) 5961 112 :=
  initialFacts.left.left.left.right.enlarge (by decide) le_rfl

theorem nextEdge : Deduction context (edge key image upperCut) 5961 113 :=
  initialFacts.left.left.right.right.right.enlarge (by decide +kernel) le_rfl

theorem highBoundary : Deduction context (below upperCut cutoff) 5961 114 :=
  initialFacts.left.left.right.left.left.right.enlarge (by decide +kernel) le_rfl

theorem leftBound : Deduction context (below leftCut upperCut) 5961 113 :=
  initialFacts.left.left.right.left.right.enlarge (by decide +kernel) le_rfl

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
