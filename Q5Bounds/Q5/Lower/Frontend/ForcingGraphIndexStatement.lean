import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexScope

/-! Packing the two chosen ranks, graph facts and stage deductions into the
actual two-witness part of the finite reflection argument. -/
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

namespace Index
open GraphKit (rankFormula)
open SetArithmetic (two)
open private Stored.guardedForall from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
variable {G : Ctx} {x y u v e b : Idx F}

private structure Paid (P : Form frame) (d : Nat) : Prop where
  make : formulaRank P ≤ 4000 → D scope P d

private theorem takeFact {P : Form frame} (p : D scope P d) : Paid P d := ⟨fun _ => p⟩

private theorem join {P Q : Form frame} (a : Paid P d) (b : Paid Q h) :
    Paid (P.conj Q) (max d h + 2) := by
  refine ⟨fun price => ?_⟩
  rw [formulaRank] at price
  obtain ⟨p,q⟩ := max_le_iff.mp price
  apply ((a.make p).andI (b.make q)).enlarge _ (by omega)
  simp only [formulaRank,K]; omega

structure Boundary : Prop where
  below : D scope (mem kappa (arrive W)) (ceiling+2000)
  high : D scope (mem lambda (arrive R)) (ceiling+2000)
  edge : D scope (Stored.J2 (arrive E) kappa lambda) (ceiling+2000)

structure SegmentFacts : Prop where
  cut : D scope (boundLaw (arrive W) lambda) ceiling
  stage : D scope (atGraph kappa dcStage) (ceiling+5000)
  level : D scope (levelLaw (arrive L) kappa) ceiling
  infinity : D scope (atGraph kappa aboveOmega) ceiling

theorem statement (r : Existence) (v : Boundary) (f : SegmentFacts) : Ranks := by
  have names := join (takeFact hW) (join (takeFact hK) (join (takeFact hT) (takeFact hL)))
  have bounds := join (takeFact f.cut) (join (takeFact wr)
      (join (takeFact v.below) (takeFact v.high)))
  have ranks := join (takeFact v.edge) (join (takeFact f.stage) (join (takeFact f.level)
      (join (takeFact fixed) (takeFact f.infinity))))
  exact close r (((join names (join bounds ranks)).make (priceDescription ..)).enlarge
    le_rfl (by decide))

end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
