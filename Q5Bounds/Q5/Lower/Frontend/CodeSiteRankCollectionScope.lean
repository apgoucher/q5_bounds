import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionLevels
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionBoxes

/-! # Weaken the chosen ranks into the context containing the two truth markers -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth closedF)
open Order.Compose (Hit Goal done level)
open Force (Pf T get ap pad carry comp)
open Measure.Pinned
open Prepared.Bearing.HeadSite (expanded graphSlots)
open Q5Bounds.DoughertyJech.Embeddings
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U V W M H L S x y z t e : Fin n}

theorem Levels.map (b : Levels Γ e L H U V) (j : Force.extend f Γ Δ) :
    Levels Δ (f e) (f L) (f H) (f U) (f V) := by
  obtain ⟨Y,p⟩ := b.witness
  exact ⟨b.box.map j,b.left.map j,⟨f Y,carry j p⟩,carry j b.linked,carry j b.small,
    fun i => b.subs (comp j i),fun i => b.lift (comp j i)⟩

theorem withScope (paid : Payment Ω) : WithScope Ω := by
  intro n Γ α e W M L S a d go
  refine pad (withLevels (d:=d+2000) e a ?_) (by unfold T; omega)
  intro m Δ f i H U V b
  refine withTags (comp e i) (a.map i) b ?_
  intro l Θ g j tags
  have k := comp i j
  have p := b.map j
  refine go k (g H) (g U) (g V) (p.toScope (paidAt (comp e k) paid) tags) ?_ (p.names (a.map k))
  intro r Ξ z t X sub
  exact pad (p.lift t X sub) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
