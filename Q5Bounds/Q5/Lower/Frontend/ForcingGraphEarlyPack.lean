import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyBirth
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphLevels

/-! # Close the two levels to obtain the input for the graph transfer
The witnesses are chosen in the single ambient context used by the rank
derivation, so their guards and their defining laws remain available. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Uniform (inputScope)
open Graph (C up)
open GraphKit (ambient depth Clause levelFormula stageAbove boundedStage)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both)
open VonNeumannArithmetic (entry andF)
open Force (K)
open Stored (H D J imageOf six)
open GraphKit.Premise (aboveOmega)
open RawCollect (guardRank)
open Source.Forcing.Realize (dcStage)
variable {F : Ctx} {Γ : Assumptions F} {d h k n : Nat}
  {a c t : Idx F}

private theorem choose {P Q : Form (.raw :: F)}
    (e : D Γ (P.existsFreeTop Kind.raw) 200)
    (rk : formulaRank P ≤ 4000) (rq : formulaRank Q ≤ 4000)
    (s : D (P :: liftHyps .raw Γ) Q d) :
    D Γ (Q.existsFreeTop Kind.raw) (max 200 d + 5) := by
  obtain ⟨u,ru,hu⟩ := e
  obtain ⟨v,rv,hv⟩ := s
  refine ⟨u.exE v.exIHere,?_,?_⟩
  · erw [rank_exE,rank_exIHere,formulaRank_ex]
    simp only [sortRank,K] at *
    omega
  · erw [height_exE,height_exIHere]
    omega

theorem install (ranks : Ranks) : Segment := by
  have p := priceNames (.here : Idx before) (up .here)
  simp only [fourNames,threeNames,formulaRank_ex,sortRank,Nat.zero_max] at p
  have inner := choose birthW (by decide +kernel) p ranks
  have q := priceNames (.here : Idx before) (up .here)
  simp only [fourNames,formulaRank_ex,sortRank,Nat.zero_max] at q
  exact (choose birthL (by decide +kernel) q inner).enlarge le_rfl (by decide)

theorem remaining (ranks : Ranks) : Local.GraphDomain.remaining :=
  Gap.conclude (install ranks)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
