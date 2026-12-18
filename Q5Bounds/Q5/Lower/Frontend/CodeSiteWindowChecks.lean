import Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowDense
import Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowAgree

/-! # The two selector checks at the same window -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction CodeInduction.ForcedFinish
open Force (comp)
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Atoms.EqLogic (memAt)
open Power.Recode
variable {Ω : List (HF.Formula 1)}

attribute [local irreducible] row Atoms.EqLogic.active memAt

/-- The assignment property is needed only on the labels chosen for
the selector. Its rank restriction follows from the family stage. -/
def SuppliesRoster (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    {B δ K σ c J S U W M : Fin n},
    Window Γ α B δ K σ c J S → Force.extend α (expanded (target (site Ω))) Γ →
    Universe Γ α U W M → Common.Roster Γ (targetSite α) S J σ

theorem WindowChecks.ofRoster (D : Reflects Ω) (R : SuppliesRoster Ω)
    (paid : closedAtInput possible.rule.sentence ∈ Ω)
    (least : closedAtInput firstRule.sentence ∈ Ω) : WindowChecks Ω := by
  intro n Γ α e U W M un B δ K σ c J S a support
  refine ⟨support,?_,?_⟩
  · intro m Δ f j p X t vp xb tx d go
    have b := a.map j
    have k := comp e j
    refine b.dense (d:=d) k (un.map j) D paid least (R b k (un.map j)) ?_ vp xb tx
    intro l Ξ g i q y r vq qp inside yx ly lr vr qr source
    apply go i q y r vq qp inside yx ly lr vr qr
    rw [selectionMap]
    exact source
  · intro m Δ f j p x y z r s vp sep xb yx pr l zx ps v
    rw [selectionMap] at l v
    exact (a.map j).agree (comp e j) (un.map j) p x y z r s vp sep xb yx pr l zx ps v

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Transversal
end
