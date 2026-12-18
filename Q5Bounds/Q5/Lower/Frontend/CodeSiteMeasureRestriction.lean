import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueFunded
import Q5Bounds.Q5.Lower.Frontend.CodeSitePureInputs
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankOmegaRules
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureTestReflect
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRestrictTransfer

/-! # Relativizing a huge pair in the lower listing

Construct the region at the very name carried in slot zero. The power
set input comes from the lower decision procedure. None of the laws
being proved about the measure occur among the premises. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0
open SetArithmetic (rename)
open CodeInduction
open GraphKit (depth depth_rename)
open Force (T Bundle Pf tr pad)
open Q5Bounds.Frontend.SetProof.Order (closed)
open Measure.Pinned (targetSite)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private closedAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureTestReflect

namespace Restriction

private def hypotheses : List (HF.Formula 7) :=
  [closed 7 Order.eqRefl, closed 7 Order.eqSymm, closed 7 Order.eqTrans,
    closed 7 Order.eqMem, rename (fun _ => 0) Line.regionF]

private theorem small : ∀ q ∈ hypotheses, depth q ≤ 2^220 := by
  intro q i
  simp only [hypotheses,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl|rfl|rfl|rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  rw [depth_rename]
  exact Line.region_depth.trans (by decide)

private theorem env : Measure.Restrict.Assumptions hypotheses 0 :=
  ⟨⟨List.get_mem hypotheses (0 : Fin 5), List.get_mem hypotheses (1 : Fin 5),
     List.get_mem hypotheses (2 : Fin 5), List.get_mem hypotheses (3 : Fin 5)⟩,
    Measure.take (List.get_mem hypotheses (4 : Fin 5))⟩

attribute [local irreducible] tr

theorem required {ps : List (HF.Formula 5)}
    (head : Power.Recode.AtHead (Funded.inputs ps))
    (derive : ∀ {Γ : List (HF.Formula 7)}, Measure.Restrict.Assumptions Γ 0 →
      Measure.Pr Γ (Measure.down 0) (10^10)) :
    Required ps (Measure.down 0) := by
  intro n Γ α W M L H t ρ j S u c
  have h := c.frame.head
  have A := Listing.basis h.origin
  have reg := regionAt (Power.powers Funded.powerPaid
    (Power.Recode.ofDecision Funded.recodePaid head))
    (common (pairing _) (Union.bounded Funded.unionPaid))
    (Listing.omega Funded.numerals) h.origin h.un
  have E := ForcedUnique.equalities (h:=129*T) A h.un.closure c.frame.ready.live (by decide)
  have b : Bundle.Ready Γ (targetSite α) (α 13) ρ hypotheses (129*T) := by
    refine ⟨⟨fun q i => ?_⟩,c.frame.ready.live,c.frame.ready.names⟩
    simp only [hypotheses,List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl|rfl|rfl|rfl|rfl
    · exact closedAt E.refl
    · exact closedAt E.symm
    · exact closedAt E.trans
    · exact closedAt E.mem
    rw [Force.trRename]
    exact reg
  exact pad (b.force (derive env) le_rfl small A.order (by decide)) (by decide)

end Restriction
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
