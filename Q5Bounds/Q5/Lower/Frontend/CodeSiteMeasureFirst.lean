import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFirstEdge
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphAtomic

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T get pad comp carry checkAt named tr Bundle)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {B W M L H k z J s j : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt

open private Collection.riseAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionDomain

open private shorten from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegionHead
open private Checked.Card.above from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMoves

theorem Head.firstCheck (a : Head ps Γ α W M L H t B k)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ l, Checked.Card.FirstCheck Δ (f ∘ α) l →
        Inside Δ (targetSite (f ∘ α)) (f L) l 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d T + 2^121) := by
  refine pad (Prepared.Bearing.withExpandedSaddle (d:=max d T + 2^120) a.origin ?_) (by omega)
  intro m Δ f i θ z y saddle
  have b := a.map i
  obtain ⟨_,_,_,kl,lt⟩ := Collection.placeFirst b.origin b.un saddle
  have o := Order.Compose.ordOfReg b.high.data.low.reg
  have hi := Order.Compose.trans o (Checked.Card.above b.origin b.un) lt
  let P := HF.Formula.mem θ (f (α 9))
  have j := Force.addContext Δ P
  have sm : Pf (P :: Δ) P 0 := get List.mem_cons_self
  have r : Pf (P :: Δ) .bot (max d T + 6+2500) := by
    refine pad (Upper.withOrdinal (d:=max d T+6) (x:=θ) (b.map j).origin (b.map j).high.data
      Funded.checkPaid Funded.checkLowPaid sm ?_) (by omega)
    intro k Θ g u l ck low
    refine pad (shorten (d:=d) (α:=g ∘ f ∘ α) low ?_) (by unfold T;omega)
    intro Ξ w live
    have v := comp j (comp u w)
    exact go (comp i v) l ⟨g θ,carry v saddle.low, carry v saddle.high,
      carry v kl,carry v lt, Decide.carryCheck w ck⟩ live
  exact pad (r.inlineProof hi) (by omega)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
