import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueLarger
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphOrder
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionScope
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedTransfer

/-! # The remaining seed obligations after both cardinal proofs

The signed point transfer, its rank witnesses and its collection rules
are already available at the funded head. No extra filter is used here.
-/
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

open Superhuge (subset both)
open Two (domain orderType)
open Force (edge carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt active carryEq carryActive)
open Collection.Cross (Run ReadyRooms Boxes Up Down)
variable {x y p q S u : Fin n}

attribute [local irreducible] memAt eqAt

open Collection.Cross (withScope upPointed upBijective)

theorem orderUp : OrderUp := upPointed (0 : Fin 4) 2

theorem Transport.funded (ps : List (HF.Formula 5)) : Transport ps :=
  Transport.ofPoints Measure.Pinned.Signed.Calc.run (withScope Funded.collectionPaid)
    Funded.collectionPaid orderUp

theorem largerCardinal (ps : List (HF.Formula 5)) :
    Required ps (Superhuge.uncountableCardinal 2) := by
  intro n Γ α W M L H t ρ j S u c
  exact Larger.card (Transport.funded ps) (upBijective (0 : Fin 5) 1 2) c

theorem outstanding
    (fiber : Required ps (Measure.Seed.fiber 4 5 6 2))
    (support : Required ps (Measure.Seed.Support.test 1 3 4 5 6))
    (down : Required ps (Measure.down 0))
    (first : Required ps (Measure.first 1 2))
    (next : Required ps (Measure.next 1 2))
    (slice : ∀ z, Required ps (Measure.Seed.slice z 4 5 6 2)) :
    Outstanding ps :=
  ⟨fiber,support,largerCardinal ps,down,first,next,slice⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
