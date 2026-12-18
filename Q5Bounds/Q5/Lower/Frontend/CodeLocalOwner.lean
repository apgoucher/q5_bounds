import Q5Bounds.Q5.Lower.Frontend.CodeLocalCritical

/-! # The owner test at the displayed critical cutoff -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

variable {r h : Nat}

abbrev owner (c : Raw inputScope) := pullNext levelPattern (oneArg c)
abbrev ownership (c : Raw inputScope) : Form inputScope := (owner c).existsFreeTop Kind.raw
abbrev levelWithImage (c : Raw inputScope) : Form inputScope :=
  ((low.conj (owner c)).conj imageExists).existsFreeTop Kind.raw

theorem reflectOwner {c : Raw inputScope} (small : Deduction context (below c cutoff) r h) :
    Deduction context ((ownership c).imp (bounded cutoff (owner c))) (max 5961 r) (max 110 h + 1) := by
  have d : Deduction context (graphLaw cutoff levelPattern (oneArg c))
      (max 5961 r) (max 110 h + 1) := by
    apply reflectAt (U := [.raw]) (P := levelPattern) (closed := fun i => by cases i with | there j => cases j)
      (inLevel (.head _)) (oneArg c) (r := r) (h := h)
    intro i
    cases i with
    | here => exact small
    | there i => cases i
  erw [graphLaw,existence,subst_exists] at d
  exact d

theorem ownerRank (c : Raw inputScope) : formulaRank (owner c) ≤ 2520 := by
  unfold owner pullNext inst Formula.substituteFree
  rw [formulaRank_subst]
  decide +kernel

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local
