import Q5Bounds.Q5.Lower.Frontend.CodeSearchForwardLaws
import Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueFinal

/-! # Numerical equation comparison from three fixed forcing tests

The input theory supplies all ground inductions. The uniqueness
argument uses the graph-index induction only in the ground theory. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
open Q5Bounds.Q5.Lower
open LaverWA0 Force
variable {Ω : List (HF.Formula 1)}

abbrev input (Ω : List (HF.Formula 1)) := extra (ForcedUnique.Indices.augment Ω)

theorem inputBackground (h : Background Ω) : Background (base (input Ω)) :=
  background (extraBackground (ForcedUnique.Indices.insert h))

theorem uniqueAt (Ω : List (HF.Formula 1)) :
    Uniqueness (site (input Ω)) progressSite := by
  have law : closedAtInput ForcedUnique.Indices.ax ∈ base (input Ω) :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ List.mem_cons_self))))))))
  intro m Δ f i p v
  have t := ForcedUnique.setup (collectionInputs _) (collectionKept law) i v
  exact ⟨pad t.add (by decide), pad t.mul (by decide)⟩

theorem equationsAt (h : Fixed (site (input Ω)) progressSite) :
    Equations (site (input Ω)) progressSite := by
  intro B r σ x y
  exact combine (Ω:=ForcedUnique.Indices.augment Ω) h (uniqueAt Ω) σ x y

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end
