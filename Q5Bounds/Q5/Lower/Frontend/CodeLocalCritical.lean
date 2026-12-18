import Q5Bounds.Q5.Lower.Frontend.CodeLocalRank

/-! # The owner test at the displayed critical cutoff -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

variable {r h : Nat}

open private Q5Bounds.Q5.Lower.GraphKit.transitivity from Q5Bounds.Q5.Lower.GraphFacts

theorem lowerBelow : Deduction context (below leftCut cutoff) 5961 115 := by
  have ht : Test.deduction Q5Bounds.Q5.Lower.GraphKit.transitivity ∈ standard requests :=
    List.mem_append_left _ (.tail _ (.tail _ (.head _)))
  have mid : Deduction context (below leftCut image) 5961 113 :=
    initialFacts.left.left.right.left.right.enlarge (by decide +kernel) le_rfl
  have law : Deduction context
      ((below leftCut image).imp ((below image cutoff).imp (below leftCut cutoff))) 5961 111 :=
    ((((test ht).allEBound cutoff).allEBound image).allEBound leftCut).enlarge (by decide +kernel) le_rfl
  exact ((law.mp mid).mp imageBelow).enlarge (by decide +kernel) le_rfl

theorem startBelow : Deduction context (below start cutoff) 5961 116 := by
  have ht : Test.deduction Q5Bounds.Q5.Lower.GraphKit.transitivity ∈ standard requests :=
    List.mem_append_left _ (.tail _ (.tail _ (.head _)))
  have lower : Deduction context (below start leftCut) 5961 113 :=
    initialFacts.left.left.right.left.left.enlarge (by decide +kernel) le_rfl
  have law : Deduction context
      ((below start leftCut).imp ((below leftCut cutoff).imp (below start cutoff))) 5961 111 :=
    ((((test ht).allEBound cutoff).allEBound leftCut).allEBound start).enlarge (by decide +kernel) le_rfl
  exact ((law.mp lower).mp lowerBelow).enlarge (by decide +kernel) le_rfl

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
