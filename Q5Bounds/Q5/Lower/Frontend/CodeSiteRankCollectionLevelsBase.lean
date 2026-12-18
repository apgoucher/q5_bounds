import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionDomain
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedBox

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
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U V W M H L S x y z t e : Fin n}

structure Levels (Γ : List (HF.Formula n)) (e L H U V : Fin n) : Prop where
  box : Signed.Absolute.Box Γ H T
  left : Signed.Absolute.Box Γ U T
  witness : ∃ Y, Pf Γ (entry e H Y) T
  linked : Pf Γ (entry e U V) T
  small : Pf Γ (.mem U H) T
  subs : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ X, Pf Δ (Relations.subF (f U) X) 96 → Pf Δ (.mem X (f H)) T
  lift : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ X, Pf Δ (Relations.subF (f L) X) 96 → Pf Δ (.mem X (f U)) T
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end

