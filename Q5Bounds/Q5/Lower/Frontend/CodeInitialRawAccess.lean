import Q5Bounds.Q5.Lower.Frontend.CodeInitialRawSection
import Q5Bounds.Q5.Lower.Frontend.CodeInitialOps
import Q5Bounds.Q5.Lower.Frontend.CodeInitialCases

/-! # All graph inputs needed at the two ranks -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing.Realize.Critical
open CodeInduction.Quot
open CodeInduction
open RawUnion (Idx)
open Graph (up)
open GraphKit (ambient rankFormula levelFormula singleFormula Clause)
open GraphKit.Premise (atIndex)
open RawAccessibleNames (guard)
open Measure.Pinned (binary registered)
open VonNeumannArithmetic (entry andF functional)
open SetArithmetic (rename two)
open Force (Pf K get)
open Order.Compose (sub)
open Stored (D)
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow

open private Stored.readAll Stored.readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.readMember Stored.readExists from Q5Bounds.Q5.Lower.Frontend.ForcingGraphDown
open private activate from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexClosedInput

abbrev Shared (Θ : List (HF.Formula 7)) :=
  Stored.S scope seven Θ (2^253+2^243)

theorem Shared.append {Θ Ψ : List (HF.Formula 7)}
    (t : Shared Θ) (u : Shared Ψ) : Shared (Θ ++ Ψ) := by
  refine ⟨t.live,?_⟩
  intro p hp
  exact (List.mem_append.mp hp).elim (t.facts p) (u.facts p)

private def relations : List (HF.Formula 7) :=
  [covered 0 2,registered 0 (.move (.mem 0 1 : HF.Formula 2)),
   entry 0 1 2,VonNeumannArithmetic.twoStep 0 3 4,sub 1 4,fixedOn 0 3,total 0 2,.mem 4 2,
   binary rankFormula 5 3,binary rankFormula 6 4,
   atIndex GraphKit.Premise.downward 0, atIndex (functional 0) 0,
   atIndex (Binary.law GraphKit.Orders.badF) 2]

private theorem basic : Shared relations := by
  refine ⟨liveSeven,?_⟩
  intro p hp
  rw [Line.read_ambient]
  simp only [relations,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [covered,Measure.Pinned.image,Stored.readAll,Stored.readImp,Stored.readMember,
      Stored.readExists,Stored.readEntry]
    exact Stored.grow prior.inside
  · rw [registered,Local.ambientRename]; exact Stored.grow prior.tests.relate
  · rw [Stored.readEntry]; exact shortWr
  · rw [Stored.readStep]; exact shortLy
  · have i := belowImage
    rw [show two (nm (arrive W)) (nm target) = nm ∘ two (arrive W) target
        from (SetArithmetic.two_map ..).symm] at i
    rw [sub,Stored.readAll,Stored.readImp,Stored.readMember,Stored.readMember] at i ⊢
    exact Stored.grow i
  · rw [fixedOn,Stored.readAll,Stored.readImp,Stored.readMember,Stored.readEntry]
    exact shortFixed
  · rw [total,Measure.Pinned.image,Stored.readAll,Stored.readImp,Stored.readMember,
      Stored.readExists,Stored.readEntry]
    exact Stored.grow prior.domain
  · exact shortYr
  · rw [binary,Local.ambientRename,SetArithmetic.two_map]; exact shortK
  · rw [binary,Local.ambientRename,SetArithmetic.two_map]; exact shortT
  · rw [atIndex,Local.ambientRename]; exact Stored.grow prior.tests.lower
  · rw [atIndex,Local.ambientRename]
    exact Stored.grow (activate (q:=functional 0) (Stored.grow Stored.quotientFunctional))
  · rw [atIndex,Local.ambientRename]; exact Stored.grow Binary.regularityTest

private theorem moves : Shared (Initial.ops.map (registered 0)) := by
  refine ⟨liveSeven,?_⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  rw [Line.read_ambient,registered,Local.ambientRename]
  exact Stored.grow (activate (Initial.initialLaw q hq))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
