import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstExpansion
import Q5Bounds.Q5.Lower.Frontend.CodeUnionCollection
import Q5Bounds.Q5.Lower.Frontend.CodeUnionSeparation

/-! # Paying for the unrestricted equality graph before the first check -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open Force (K Pf get pad ap carry comp)
open GraphKit (depth depth_rename depth_and depth_ex)
open Hierarchy.FirstHead (renameAtomic fits room)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.Ground.renameEntry from Q5Bounds.Q5.Lower.Frontend.CodeForceMP

variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {C D p q u : Fin n} {a b : HF.Formula r} {σ : Fin r → Fin n}

open Atoms.Equation (closeFive closeFour atV atU atS separation)
open GraphKit (ambient)
open Hierarchy.FirstHead (locate)
open private RawCollect.innerP RawCollect.middleP RawCollect.outerP
  RawCollect.innerEq RawCollect.middleEq RawCollect.outerEq
  from Q5Bounds.Q5.Lower.Frontend.CodeUnionCollection
open private liftFrame from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstExpansion
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {Ω Ξ : List (HF.Formula 0)}

def graphList : List (HF.Formula 0) :=
  closeFive atV :: closeFive atU :: closeFour atS :: separation ::
    PureZFCore.sentence .union :: PureZFCore.sentence .pairing :: RawSeparate.laws

theorem graphPaid : Grounded graphList := by
  intro p h
  simp only [graphList,List.mem_cons] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|h
  · rw [RawCollect.innerEq]
    exact (RawCollect.atFive (P:=RawCollect.innerP)
      ((Atoms.Equation.cellDepth ..).trans (by decide))).enlarge (by decide) (by decide)
  · rw [RawCollect.middleEq]
    exact (RawCollect.atFive (P:=RawCollect.middleP)
      ((Atoms.Equation.rowDepth ..).trans (by decide))).enlarge (by decide) (by decide)
  · rw [RawCollect.outerEq]
    exact (RawCollect.atFour (P:=RawCollect.outerP)
      ((Atoms.Equation.blockDepth ..).trans (by decide))).enlarge (by decide) (by decide)
  · exact RawSeparate.ground.enlarge (by decide) (by decide)
  · exact RawUnion.ground.enlarge (by decide) (by decide)
  · exact Pairing.ground.enlarge (by decide) (by decide)
  · exact (RawSeparate.startLaws _ h).enlarge (by decide) (by decide)

theorem appendPaid (a : Grounded Ω) (b : Grounded Ξ) : Grounded (Ω ++ Ξ) := by
  intro p h
  exact (List.mem_append.mp h).elim (a p) (b p)

theorem worldOf (i : Ω ⊆ Ξ) : Force.extend id (world Ω) (world Ξ) := by
  intro P h
  rw [renameId]
  rcases List.mem_cons.mp h with rfl|h
  · exact .head _
  rcases List.mem_cons.mp h with rfl|h
  · exact .tail _ (.head _)
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  apply List.mem_map_of_mem
  rcases List.mem_cons.mp hp with rfl|hp
  · exact .head _
  rcases List.mem_cons.mp hp with rfl|hp
  · exact .tail _ (.head _)
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
  apply List.mem_map_of_mem
  simp only [failureFrame,List.mem_cons,List.mem_append] at hv ⊢
  have j : v ∈ Ω.map (Order.closed 3) → v ∈ Ξ.map (Order.closed 3) := by
    intro a
    obtain ⟨u,b,rfl⟩ := List.mem_map.mp a
    exact List.mem_map_of_mem (i b)
  tauto

def graphLaws := graphList.map closedAtInput

theorem graphClosed : Atoms.Equation.Closed (world graphList) graphLaws := by
  intro p h
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp h
  have a : Order.closed 3 q ∈ failureFrame graphList :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (List.mem_append_left _ (List.mem_map_of_mem hq)))))))
  have g := liftFrame _ a
  rw [Order.closed,Line.rename_comp,show (Fin.succ ∘ Fin.succ : Fin 3 → Fin 5) ∘
      (Fin.elim0 : Fin 0 → Fin 3) = Fin.elim0 from funext fun i => i.elim0] at g
  have j := congrArg (rename (fun _ => (0 : Fin 5))) eq
  simp only [closedAtInput,Line.rename_comp,show (fun _ : Fin 1 => (0 : Fin 5)) ∘
      (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0 from funext fun i => i.elim0] at j
  rwa [← j]

theorem graphSets : Atoms.Equation.Sets graphLaws := by
  constructor
  · constructor
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  · exact .tail _ (.tail _ (.tail _ (.head _)))

theorem graphExpansion : Atoms.EqLogic.Expansion (world graphList) site :=
  graphSets.expansionAt ⟨.head _, .tail _ (.head _), .tail _ (.tail _ (.head _))⟩ graphClosed site

theorem locateOfOrder (a : FundedOrder) (paid : Grounded Ω)
    (o : Force.Preorder (world Ω) site) : Stored.D tables (ambient locate positioned) ceiling := by
  have small : Ω ⊆ graphList ++ Ω := fun _ h => List.mem_append_right _ h
  have large : graphList ⊆ graphList ++ Ω := fun _ h => List.mem_append_left _ h
  exact locateOfExpansion a (appendPaid graphPaid paid) (o.map (worldOf small))
    (graphExpansion.map (worldOf large))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end

