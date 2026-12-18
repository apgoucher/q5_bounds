import Q5Bounds.Q5.Lower.Frontend.CodeInitialFinish
import Q5Bounds.Q5.Lower.Frontend.CodeInitialRawUpper
import Q5Bounds.Q5.Lower.Frontend.CodeInitialRawOrd
import Q5Bounds.Q5.Lower.Frontend.CodeInitialRawFunctions
import Q5Bounds.Q5.Lower.Frontend.CodeInitialRawAccess
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexFinish

/-! # Both order laws in the shared seven-name scope -/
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

open private relations basic moves from Q5Bounds.Q5.Lower.Frontend.CodeInitialRawAccess
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

theorem assembleBounded : ∃ Θ : List (HF.Formula 7),
    Θ.length ≤ 512 ∧ (∀ p ∈ Θ, price p ≤ K) ∧ Shared Θ ∧ Initial.Context Θ 0 1 2 3 4 5 6 ∧
    Pf Θ (atIndex GraphKit.Orders.both 5) (2^241) := by
  obtain ⟨U,lu,pu,su,u⟩ := rawUpper
  obtain ⟨A,la,pa,sa,av,ao⟩ := rawOrd
  obtain ⟨F,lf,pf,sf,ra,lv,si⟩ := rawFunctions
  let M := Initial.ops.map (registered (0 : Fin 7))
  let Θ := U ++ (A ++ (F ++ (relations ++ M)))
  have S := Shared.append su (Shared.append sa (Shared.append sf (Shared.append basic moves)))
  have i : Force.extend id U Θ := by
    intro p h
    rw [renameId]
    exact List.mem_append_left _ h
  have j : ∀ p ∈ A, p ∈ Θ := fun _ h => List.mem_append_right _ (List.mem_append_left _ h)
  have k : Force.extend id F Θ := by
    intro p h
    rw [renameId]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))
  have l (idx : Fin 13) : Pf Θ (relations.get idx) 0 :=
    get (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ (List.get_mem ..)))))
  have t : Initial.Tests Θ 0 := fun _ h =>
    get (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_map_of_mem h)))))
  have c : Initial.Core Θ 0 1 2 3 4 5 6 :=
    ⟨u.map i,⟨l 0,l 1,l 2,l 3,l 4,l 5⟩,ra.map k,
     l 6,l 7,l 8,l 9,av.weaken j,ao.weaken j⟩
  have z : Initial.Context Θ 0 1 2 3 4 5 6 :=
    ⟨c,lv.map k,si.map k,l 10,l 11,t.subset,t.laws⟩
  refine ⟨Θ,?_,?_,S,z,z.both t (l 12)⟩
  · have h : (relations ++ M).length = 30 := by decide
    dsimp only [Θ]
    rw [List.length_append,List.length_append,List.length_append]
    omega
  · have tail : ∀ p ∈ relations ++ M, price p ≤ K := by decide +kernel
    intro p hp
    rcases List.mem_append.mp hp with v|v
    · exact pu p v
    rcases List.mem_append.mp v with w|w
    · exact pa p w
    exact (List.mem_append.mp w).elim (pf p) (tail p)

theorem assembleFull : ∃ Θ, Shared Θ ∧ Initial.Context Θ 0 1 2 3 4 5 6 ∧
    Pf Θ (atIndex GraphKit.Orders.both 5) (2^241) := by
  obtain ⟨Θ,_,_,usable⟩ := assembleBounded
  exact ⟨Θ,usable⟩

theorem fundedOrder : FundedOrder := by
  obtain ⟨Θ,sh,_,h⟩ := assembleFull
  have t := h.transport le_rfl sh
  rw [Line.read_ambient,atIndex,Local.ambientRename] at t
  exact Stored.grow t

/-- The remaining initial graph deduction only concerns the failure of
dependent choice. All order premises are now discharged in the same scope. -/
abbrev Exclusion := D tables (ambient ((Hierarchy.FirstHead.bad 2).imp .bot) positioned) ceiling

theorem pendingOfExclusion (h : Exclusion) : Pending := ⟨fundedOrder,h⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC
end
